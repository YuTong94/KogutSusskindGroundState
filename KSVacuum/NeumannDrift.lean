import KSVacuum.NeumannBounds

/-!
# Control the drift by the second derivatives of Neumann tests
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

namespace Test
variable {B : Box I} (v : Test B) (P : Potential I)

/-- Integrate the derivative of xᵢ (∂ᵢ v)² and complete a square. -/
theorem coordinate (i : I) :
    B.J (v.g i ^ 2) ≤ 4 * B.J ((coord i * v.h i i)^2) := by
  have d := B.flux i ((Slope.coordinate i).mul ((v.dg i i).mul (v.dg i i)))
    (by intro x hx; simp [v.normal i x hx])
  let u := coord i * v.h i i
  have a : (v.g i + (2 : ℝ) • u)^2 + v.g i ^ 2 =
      (2 : ℝ) • (1 * (v.g i * v.g i) + coord i * (v.h i i * v.g i + v.g i * v.h i i)) +
      (4 : ℝ) • (u^2) := by
    ext x
    simp [u]
    ring
  have e := congrArg B.J a
  rw [map_add, map_add, map_smul, map_smul, d, smul_zero, zero_add, smul_eq_mul] at e
  exact (le_add_of_nonneg_left (B.sq _)).trans_eq e

theorem gradient {R : ℝ} (hr : ∀ i x, x ∈ B.carrier → |coord i x| ≤ R) :
    (∑ i, B.J (v.g i ^ 2)) ≤ 4 * R^2 * ∑ i, B.J (v.h i i ^ 2) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => (v.coordinate i).trans ?_
  rw [mul_assoc, ← smul_eq_mul (R^2), ← map_smul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply B.mono
  intro x hx
  simp only [pow_apply, mul_apply, smul_apply, smul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hr i x hx).trans (le_abs_self _))) (sq_nonneg _)

def drift : Fn I := ∑ i, P.A i * v.g i

theorem drift_estimate {K : ℝ} (hk : ∀ x ∈ B.carrier, |(∑ i, P.A i^2) x| ≤ K) :
    B.J (v.drift P ^ 2) ≤ K * ∑ i, B.J (v.g i ^ 2) := by
  rw [← map_sum, ← smul_eq_mul K, ← map_smul]
  apply B.mono
  intro x hx
  have e := (le_abs_self _).trans (hk x hx)
  simp only [drift, pow_apply, sum_apply, mul_apply, smul_apply, smul_eq_mul] at e ⊢
  exact (univ.sum_mul_sq_le_sq_mul_sq (fun i => P.A i x) (fun i => v.g i x)).trans
    (mul_le_mul_of_nonneg_right e (sum_nonneg fun _ _ => sq_nonneg _))

theorem increment (t s : ℝ) :
    v.D (P.scaled s) - v.D (P.scaled t) = (s-t) • v.drift P := by
  simp only [D, R, drift, Potential.scaled, ← sum_sub_distrib, smul_sum,
    sub_sub_sub_cancel_right, sub_smul, smul_mul_assoc]

end Test

end KSVacuum.Neumann
