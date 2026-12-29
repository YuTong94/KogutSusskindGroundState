import KSVacuum.RectInfluenceObservables

/-!
# Decay of every parent derivative with distance to any one input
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

def labelDist (v : Vert n m l) (i : Label n m l) :=
  (Grid.torus n m l).dist v i.1.1

def linkEntry (F : (Edge n m l → Color) → ℝ) (j : Fin r → Label n m l) :=
  iteratedFDeriv ℝ r F 0 (impulse ∘ j)

namespace Influence
variable (h : Influence v R α C K F)
include h

theorem entry (j : Fin r → Label n m l) (a : Fin r) :
    |linkEntry F j| ≤ componentPrice C R α K r * exp (-(α/2^r) * labelDist v (j a)) := by
  have u : 0 ≤ tailPrice C R K r := interpolated_nonneg h.radius h.size _ _
  cases d : labelDist v (j a) with
  | zero =>
    rw [Nat.cast_zero,mul_zero,exp_zero,mul_one,componentPrice]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg u (exp_pos _).le))
    rw [linkEntry,← Real.norm_eq_abs]
    have e : 0 < r := (Nat.zero_le a.val).trans_lt a.isLt
    refine ((iteratedFDeriv ℝ r F 0).le_opNorm _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => impulse_norm (j i)))).trans
        ((h.bound _ (by rw [norm_zero]; exact h.radius.le) _ e).trans (le_abs_self _))
  | succ S =>
    have e : ¬ Near S v (j a).1.1 := by
      intro p
      have t : labelDist v (j a) ≤ S := (torus_iff _ _).mpr p
      omega
    refine (h.remote j a e).trans ?_
    rw [componentPrice,add_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (exp_pos _).le))
    rw [mul_assoc,← exp_add,Nat.cast_succ]
    exact le_of_eq (congrArg (fun x => tailPrice C R K r * exp x) (by ring))

end Influence

end KSVacuum.Haar.Forest.Rect.Mesh
