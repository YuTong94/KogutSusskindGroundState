import KSVacuum.NeumannFaces
import KSVacuum.NeumannSegment

/-!
# From localized curvature to control of the mean at a constrained minimum

The boundary has the correct sign for any reference point in the box.
At a stationary point the weighted second moment therefore costs at
most the temperature times the sum of the squared weights divided by
the conjugated lower bound.
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Cube.Matrix

namespace Box
variable (B : Box I) (U f : Fn I)

omit [DecidableEq I] in
theorem avg_sq : 0 ≤ B.avg U (f^2) := by
  rw [avg_apply]
  exact div_nonneg (B.wsq _ _) (B.partition_pos _).le

omit [DecidableEq I] in
theorem square_avg : (B.avg U f)^2 ≤ B.avg U (f^2) := by
  simpa [avg_one] using cs_sq (B.avg_sq U) f 1

omit [DecidableEq I] in
theorem avg_delta (m : I → ℝ) (i : I) :
    B.avg U (delta m i) = B.avg U (coord i) - m i := by simp [delta, avg_one]

end Box

variable {B : Box I} {P : Potential I} {w m : I → ℝ} {r b R : ℝ}

theorem second_moment (hr : 0 < r) (hm : m ∈ B.carrier) (hz : ∀ i, P.A i m = 0)
    (h : ∀ z ∈ B.carrier, Lower (conjugate (P.jac z) w) b) :
    b * ∑ i, exp (w i)^2 * B.avg (r⁻¹ • P.U) (delta m i ^ 2) ≤
      r * ∑ i, exp (w i)^2 := by
  let M := B.avg (r⁻¹ • P.U)
  have e : M (b • (∑ i, exp (w i)^2 • (delta m i ^ 2))) ≤
      M (∑ i, exp (w i)^2 • (delta m i * P.A i)) := by
    apply B.avg_mono
    intro x hx
    simpa only [sum_apply, smul_apply, smul_eq_mul, pow_apply, mul_apply, delta_apply,
      hz, sub_zero, mul_assoc] using force hm hx h
  simp only [map_smul, map_sum, smul_eq_mul] at e
  apply e.trans
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left (displacement P hm hr i) (sq_nonneg _)

theorem mean_square (hr : 0 < r) (hm : m ∈ B.carrier) (hz : ∀ i, P.A i m = 0)
    (hb : 0 < b) (i : I) (hi : w i = 0) (hw : ∑ j, exp (w j)^2 ≤ R)
    (h : ∀ z ∈ B.carrier, Lower (conjugate (P.jac z) w) b) :
    b * (B.avg (r⁻¹ • P.U) (coord i) - m i)^2 ≤ r * R := by
  have e := second_moment hr hm hz h
  apply le_trans _ (e.trans (mul_le_mul_of_nonneg_left hw hr.le))
  apply mul_le_mul_of_nonneg_left _ hb.le
  rw [← Box.avg_delta]
  apply (B.square_avg _ _).trans
  have a := single_le_sum (f := fun j => exp (w j)^2 * B.avg (r⁻¹ • P.U) (delta m j ^ 2))
    (fun _ _ => mul_nonneg (sq_nonneg _) (B.avg_sq _ _)) (mem_univ i)
  rwa [hi, exp_zero, one_pow, one_mul] at a

end KSVacuum.Neumann
