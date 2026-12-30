import KSVacuum.WeakQuotientFreeCount

/-!
# The six free-particle factors in the microscopic constant
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian.Spatial

open Matrix
open scoped Quaternion

open Hodge Oscillator Initialization QuotientVolume
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

/-- Each of the six constant modes contributes (2πv)⁻¹ᐟ². All remaining
frequencies use the ordinary oscillator density. -/
theorem oscillator_particles {v : ℝ} (hv : 0 < v) :
    oscillatorConstant hn r v = (1 / (2*π*v)) ^ 3 *
      ∏ i : Index N with freq hn r 0 i ≠ 0,
        √((freq hn r 0 i / sinh (v*freq hn r 0 i)) / (2*π)) := by
  unfold oscillatorConstant
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Index N => freq hn r 0 i = 0)]
  congr 1
  · have e :
        (∏ i : Index N with freq hn r 0 i = 0, frequencyFactor v (freq hn r 0 i)) =
          ∏ _i ∈ univ.filter (fun i : Index N => freq hn r 0 i = 0), √(1 / (2*π*v)) := by
      apply prod_congr rfl
      intro i hi
      rw [frequencyFactor,ite_eq_left (mem_filter.mp hi).2,div_div,mul_comm v]
    rw [e,prod_const,six_zero,show (6:ℕ) = 2*3 by decide,pow_mul]
    rw [sq_sqrt (by positivity)]
  · apply prod_congr rfl
    intro i hi
    exact congrArg Real.sqrt (congrArg (· / (2*π)) (ite_eq_right (mem_filter.mp hi).2))

end KSVacuum.Weak.Gaussian.Spatial
