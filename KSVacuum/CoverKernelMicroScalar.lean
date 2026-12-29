import KSVacuum.CoverKernelMicroOrder
import KSVacuum.RegularUpperSpacetime

/-!
# A common initial scalar and its period-independent offset price
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

variable {a c v : ℝ} (u : ℕ → ℝ)

/-- The four constant cover coefficients of the negative logarithm. -/
def correctionScalar (u : ℕ → ℝ) (a : ℝ) := ∑ j ∈ range 4, a^j * u j

def initialScalar (u : ℕ → ℝ) (a c : ℝ) := heatScalar a c - correctionScalar u a

def offsetPrice (u : ℕ → ℝ) := ∑ j ∈ range 4, |u j|

theorem offsetPrice_nonneg : 0 ≤ offsetPrice u := sum_nonneg fun _ _ => abs_nonneg _

theorem correctionScalar_bound (p : 0 < a) (e : a ≤ 1) :
    |correctionScalar u a| ≤ offsetPrice u := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg p.le j)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ p.le e)

theorem heatScalar_eq (p : 0 < a) (q : 0 < c) :
    heatScalar a c = baseScalar a c + 2 * log 2 := by
  rw [heatScalar,baseScalar,log_mul two_ne_zero (heatScale_pos (mul_pos p q)).ne']
  ring

theorem initial_offset (p : 0 < a) (q : 0 < c) (e : a ≤ 1) (w : 1 ≤ log (2/a))
    (t : 0 ≤ v) :
    baseScalar a c*v - initialScalar u a c*v ≤ offsetPrice u*v*log (2/a) := by
  have h := (le_abs_self _).trans (correctionScalar_bound u p e)
  have b : baseScalar a c - initialScalar u a c ≤ offsetPrice u := by
    rw [initialScalar,heatScalar_eq p q]
    linarith only [h,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right b t).trans
    (le_mul_of_one_le_right (mul_nonneg (offsetPrice_nonneg u) t) w)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
