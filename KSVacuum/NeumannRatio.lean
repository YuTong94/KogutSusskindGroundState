import KSVacuum.NeumannOscillation

/-!
# Lemma 5 for normalized Gibbs marginals on common finite boxes
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P Q : Potential I} {G : Hessian.Grid I} {α c M C D r V : ℝ} {k : ℕ}
variable (p : I → Prop) [DecidablePred p]

omit [DecidableEq I] [Fintype I] [DecidablePred p] in
theorem sensitivity_nonneg (hc : 0 < c) (hm : 0 ≤ M) (hC : 0 ≤ C) :
    0 ≤ sensitivity α c M C V k := by
  have h := budget_nonneg V (decay α c M) k
  unfold sensitivity
  positivity

/-- The marginal log ratio, with the sum of the actual coordinate widths. -/
theorem marginal_ratio (h : Regular B P G α c M) (l : Regular B Q G α c M)
    (growth : G.Growth V k) (hv : 0 ≤ V) (hr : 0 < r) (hC : 0 ≤ C)
    (a : ∀ i : Pins p, Agreement B P Q G α C D i.val)
    {x : Pins p → ℝ} (hx : x ∈ (B.part p).carrier) :
    |log (B.marginalDensity p (r⁻¹ • Q.U) x) - log (B.marginalDensity p (r⁻¹ • P.U) x)| ≤
      r⁻¹ * (sensitivity α c M C V k * attenuation (decay α c M) D) *
        ∑ i : Pins p, (B.hi i.val - B.lo i.val) := by
  have v := h _ B.nonempty
  apply Box.log_absolute (B.marginal_pos p _) (B.marginal_pos p _) (B.marginal_one p _)
    (B.marginal_one p _) x
  intro y hy
  let f := B.logDensity p (r⁻¹ • Q.U) - B.logDensity p (r⁻¹ • P.U)
  have d := fun i : Pins p => (B.score p Q r i).sub (B.score p P r i)
  change |f y - f x| ≤ _
  apply oscillation d _ _ hx hy
  · intro i z hz
    simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left
      (mean_force p h l growth hv hr i.val (a i) v.gap v.exponent v.size hC hz) (inv_pos.mpr hr).le
  · exact mul_nonneg (inv_pos.mpr hr).le
      (mul_nonneg (sensitivity_nonneg v.gap v.size hC) (atten_pos _ _).le)

/-- A single constant per pin for boxes of bounded width. -/
theorem lemma_five_marginal (h : Regular B P G α c M) (l : Regular B Q G α c M)
    (growth : G.Growth V k) (hv : 0 ≤ V) (hr : 0 < r) (hC : 0 ≤ C)
    (a : ∀ i : Pins p, Agreement B P Q G α C D i.val)
    {R : ℝ} (widths : ∀ i : Pins p, B.hi i.val - B.lo i.val ≤ R)
    {x : Pins p → ℝ} (hx : x ∈ (B.part p).carrier) :
    |log (B.marginalDensity p (r⁻¹ • Q.U) x / B.marginalDensity p (r⁻¹ • P.U) x)| ≤
      (R * sensitivity α c M C V k) * Fintype.card (Pins p) * r⁻¹ *
        exp (-(decay α c M/2) * D) := by
  have v := h _ B.nonempty
  have e : 0 ≤ r⁻¹ * (sensitivity α c M C V k * attenuation (decay α c M) D) :=
    mul_nonneg (inv_pos.mpr hr).le
      (mul_nonneg (sensitivity_nonneg v.gap v.size hC) (atten_pos _ _).le)
  rw [log_div (B.marginal_pos p _ _).ne' (B.marginal_pos p _ _).ne']
  apply (marginal_ratio p h l growth hv hr hC a hx).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := Finset.univ) fun i _ => widths i) e).trans_eq
  rw [sum_const, nsmul_eq_mul, card_univ, attenuation]
  ring

end KSVacuum.Neumann
