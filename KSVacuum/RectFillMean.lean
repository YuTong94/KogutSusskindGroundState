import KSVacuum.RectFillArea
import KSVacuum.RegularBlock
import KSVacuum.RectWordBlock

/-!
# Normalization error including the zero-mean fallback
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open scoped Quaternion

theorem normalized_shift (q : ℍ) (w : GroupQ) :
    ‖reprQ (normalize q w) - q‖ = |1 - ‖q‖| := by
  rw [normalize_repr]
  split
  next h =>
    rw [norm_eq_zero.mp h,sub_zero,repr_unit,norm_zero,sub_zero,abs_one]
  next h =>
    rw [show ‖q‖⁻¹ • q - q = (‖q‖⁻¹ - 1) • q by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs]
    have e : (‖q‖⁻¹-1)*‖q‖ = 1 - ‖q‖ := by rw [sub_mul,inv_mul_cancel₀ h,one_mul]
    rw [← e,abs_mul,abs_of_nonneg (norm_nonneg q)]

theorem normalized_close (q : ℍ) (w v : GroupQ) :
    dist (normalize q w) v ≤ 2 * ‖q - reprQ v‖ := by
  rw [dist_repr,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ q _).trans (add_le_add_left ?_ _)
  rw [normalized_shift]
  simpa only [repr_unit,norm_sub_rev (reprQ v) q] using abs_norm_sub_norm_le (reprQ v) q

end KSVacuum.Haar.Forest.Rect
