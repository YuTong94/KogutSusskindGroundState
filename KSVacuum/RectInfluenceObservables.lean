import KSVacuum.RectInfluenceCut

/-!
# Exponential locality of the Taylor operator and individual input directions
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Hessian Hessian.Coordinates Finset Real
variable {k n m l r N M T S : ℕ}
  {v : Vert n m l} {V : Edge n m l → GroupQ}
  {X : Edge n m l → Color}
  [NeZero n] [NeZero m] [NeZero l]
  {R α C : ℝ} {K : ℕ → ℝ} {F : (Edge n m l → Color) → ℝ}

structure Influence (v : Vert n m l) (R α C : ℝ) (K : ℕ → ℝ)
    (F : (Edge n m l → Color) → ℝ) : Prop where
  radius : 0 < R
  rate : 0 < α
  size : 0 ≤ C
  smooth : ∀ X, ‖X‖ ≤ R → ∀ j : ℕ, ContDiffAt ℝ j F X
  bound : ∀ X, ‖X‖ ≤ R → ∀ j : ℕ, 0 < j → ‖iteratedFDeriv ℝ j F X‖ ≤ K j
  outside : ∀ S X, ‖X‖ ≤ R → ‖F X - F (keep v S X)‖ ≤ C * exp (-(α*S))

def tailPrice (C R : ℝ) (K : ℕ → ℝ) (r : ℕ) := interpolated C R (fun j => 2*K j) r

def componentPrice (C R α : ℝ) (K : ℕ → ℝ) (r : ℕ) :=
  |K r| + tailPrice C R K r * exp (α/2^r)

namespace Influence
variable (h : Influence v R α C K F)
include h

theorem cut (r S : ℕ) :
    ‖iteratedFDeriv ℝ r F 0 - iteratedFDeriv ℝ r (F ∘ keep v S) 0‖ ≤
      tailPrice C R K r * exp (-(α*S/2^r)) :=
  mask_difference _ (keep_norm v S) h.radius (mul_nonneg h.rate.le (Nat.cast_nonneg S))
    h.size h.smooth (h.outside S) h.bound r

theorem remote (j : Fin r → Label n m l) (a : Fin r) (e : ¬ Near S v (j a).1.1) :
    |iteratedFDeriv ℝ r F 0 (impulse ∘ j)| ≤ tailPrice C R K r * exp (-(α*S/2^r)) := by
  rw [← Real.norm_eq_abs]
  exact masked_entry _ (keep_norm v S) h.radius (mul_nonneg h.rate.le (Nat.cast_nonneg S))
    h.size h.smooth (h.outside S) h.bound (impulse ∘ j) a (keep_zero v S _ e)
    (fun i => impulse_norm _)

theorem price_nonneg (r : ℕ) : 0 ≤ componentPrice C R α K r :=
  add_nonneg (abs_nonneg _) (mul_nonneg (interpolated_nonneg h.radius h.size _ _) (exp_pos _).le)

end Influence

end KSVacuum.Haar.Forest.Rect.Mesh
