import KSVacuum.NeumannGraph

/-!
# Uniform bounds on the test operator paired with the approximation residual
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

variable {B : Box I} {P : Potential I} {c : ℝ}

namespace Test
variable (v : Test B)

theorem gradients (hc : 0 < c) (h : Curved B P 1 c) :
    (∑ i, B.W P.U (v.g i^2)) ≤ B.W P.U (v.D P ^ 2) / c := by
  rw [le_div_iff₀' hc]
  exact le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => B.wsq _ _))
    (v.bochner_unweighted h)

theorem R_sq (hc : 0 < c) (h : Curved B P 1 c) {K : ℝ} (hk : 0 ≤ K)
    (hh : ∀ i x, x ∈ B.carrier → |P.H i i x| ≤ K) :
    (∑ i, B.W P.U (v.R P i ^ 2)) ≤ (1 + K / c) * B.W P.U (v.D P ^ 2) := by
  have b (i : I) : B.W P.U (v.R P i ^ 2) ≤
      B.W P.U (v.h i i ^ 2) + K * B.W P.U (v.g i ^ 2) := by
    rw [pow_two, v.bochner, ← smul_eq_mul K, ← map_smul]
    apply add_le_add_right
    apply B.wmono
    intro x hx
    simp only [mul_apply, pow_apply, smul_apply, smul_eq_mul]
    apply le_trans (le_of_eq (show v.g i x * (P.H i i x * v.g i x) =
      P.H i i x * (v.g i x)^2 by ring))
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hh i x hx)) (sq_nonneg _)
  apply (sum_le_sum (s := univ) fun i _ => b i).trans
  rw [sum_add_distrib, ← mul_sum]
  apply (add_le_add (v.diagonal hc.le h)
    (mul_le_mul_of_nonneg_left (v.gradients hc h) hk)).trans_eq
  ring

end Test

theorem weighted_graph (w : I → ℝ) (hc : 0 < c) (h : Curved B P 1 c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v : Test B, B.W P.U (v.DW P w ^ 2) ≤ L * B.W P.U (v.D P ^ 2) := by
  obtain ⟨K, hk, hh⟩ := B.bounded_all (fun i => P.H i i)
  refine ⟨(∑ i, (w i ^ 2)^2) * (1 + K/c), by positivity, fun v => ?_⟩
  apply (weighted_sum_sq B P.U (fun i => w i ^ 2) (v.R P)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (v.R_sq hc h hk hh) (by positivity)

/-- Keep this constant independent of how accurately f is approximated. -/
theorem residual_bound (w : I → ℝ) (hc : 0 < c) (h : Curved B P 1 c) (f : Fn I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : Test B) (a : ℝ),
      B.W P.U ((f - (v.D P + a • 1))^2) ≤ 1 → √(B.W P.U (v.DW P w ^ 2)) ≤ K := by
  obtain ⟨L, hl, r⟩ := weighted_graph w hc h
  refine ⟨√(L * (2*B.W P.U (f^2) + 2)), Real.sqrt_nonneg _, fun v a e => ?_⟩
  apply Real.sqrt_le_sqrt
  apply (r v).trans
  apply mul_le_mul_of_nonneg_left _ hl
  apply (v.constant P a).trans
  have q := sq_sub (B.wsq P.U) f (f - (v.D P + a • 1))
  rw [sub_sub_cancel] at q
  linarith

end KSVacuum.Neumann
