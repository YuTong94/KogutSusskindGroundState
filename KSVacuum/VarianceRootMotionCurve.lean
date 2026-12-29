import KSVacuum.VarianceRootMotionIntegral
import KSVacuum.VarianceRootLogJacobi
import KSVacuum.LocalJetInverseEntries

/-!
# Comparison of the nonsymmetric correction to the diagonal logarithm
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} {G : Hessian.Grid I} {i j k a : I}
  {α β γ η B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : I → ℝ} {f g : (I → ℝ) → ℝ}
  {H K P Q : Mat I}
  (p : 0 < α) (q : 0 < β) (l : α ≤ β)
variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)

variable [DecidableEq I] (m : 0 ≤ M) (u : 0 ≤ L)

def stableRate (β M L : ℝ) := decay β (lowerRate L) M / 2

def stableCost (V β M L : ℝ) (d : ℕ) := 2 * L * price V (decay β (lowerRate L) M) d

def curveChange (V β M L B C : ℝ) (d : ℕ) :=
  let D := stableCost V β M L d
  D * (B+C) * D * (M+M) + D * (C+B)

include q m u

theorem stable_positive : 0 < stableRate β M L :=
  half_pos (decay_range q (lowerRate_bounds u).1 m).1

include v in
theorem stable_nonneg (d : ℕ) : 0 ≤ stableCost V β M L d :=
  mul_nonneg (mul_nonneg zero_le_two u)
    (price_nonneg v (decay_range q (lowerRate_bounds u).1 m).1 d)

include geo v in
theorem stable_inverse (h : G.Bound β M H) (b : ∀ x, ‖x‖ ≤ L * ‖H *ᵥ x‖) :
    G.Bound (stableRate β M L) (stableCost V β M L d) H⁻¹ :=
  geo.bound v (decay_range q (lowerRate_bounds u).1 m).1 (mul_nonneg zero_le_two u)
    (nonsymmetric_inverse q m h u b (unit_of_lower b))

omit [DecidableEq I] q m u in
theorem blend_rows (h : G.Bound β M H) (k : G.Bound β M K) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : G.Bound β M (blend H K t) := by
  have b := (h.smul (sub_nonneg.mpr ht.2)).add (k.smul ht.1)
  rwa [show (1-t)*M+t*M = M by ring] at b

include geo v p in
theorem RowMotion.correction (h : RowMotion G α a S B H K) (w : RowMotion G α a S C P Q)
    (e : α ≤ stableRate β M L)
    (h₀ : G.Bound β M H) (h₁ : G.Bound β M K) (k₀ : G.Bound β M P) (k₁ : G.Bound β M Q)
    (s : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ L * ‖blend H P t *ᵥ x‖)
    (t : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ L * ‖blend K Q t *ᵥ x‖) :
    RowMotion G α a S (curveChange V β M L B C d) (logCorrection H P) (logCorrection K Q) := by
  have h₂ := fun x hx => unit_of_lower (s x hx)
  have k₂ := fun x hx => unit_of_lower (t x hx)
  apply integrate (curve_regular h₂) (curve_regular k₂)
  intro y hy
  have z : RowMotion G α a S (B+C) (blend H P y) (blend K Q y) := by
    have q₀ := h.scale (t := 1-y) (C := 1) (by
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      exact sub_le_self _ hy.1)
    have q₁ := w.scale (t := y) (C := 1) (by rw [abs_of_nonneg hy.1]; exact hy.2)
    simpa only [one_mul,blend] using q₀.add q₁
  have d₀ := stable_inverse q geo v m u (blend_rows h₀ k₀ hy) (s y hy)
  have d₁ := stable_inverse q geo v m u (blend_rows h₁ k₁ hy) (t y hy)
  have r := stable_nonneg q v m u d
  have z₀ := z.inverse p (stable_positive q m u) (h₂ y hy) (k₂ y hy) d₀ d₁ e r
  exact z₀.product p q (w.sub h) (k₀.sub h₀) (add_nonneg m m) d₁ e r

end KSVacuum.Perturbed.Variance.Roots
