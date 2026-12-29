import KSVacuum.RectWordNormalize

/-!
# Two-sided invariant chordal distance for the cell words
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open scoped Quaternion
variable (g h f u : GroupQ)

theorem dist_repr : dist g h = ‖reprQ g - reprQ h‖ := dist_eq_norm_sub (reprQ g) (reprQ h)

@[simp] theorem shift_left : dist (f * g) (f * h) = dist g h := by
  rw [dist_repr, dist_repr g, map_mul, map_mul, ← mul_sub, norm_mul, repr_unit, one_mul]

@[simp] theorem shift_right : dist (g * f) (h * f) = dist g h := by
  rw [dist_repr, dist_repr g, map_mul, map_mul, ← sub_mul, norm_mul, repr_unit, mul_one]

@[simp] theorem reverse_dist : dist g⁻¹ h⁻¹ = dist g h := by
  rw [dist_repr, dist_repr g, inv_repr, inv_repr, ← star_sub, Quaternion.norm_star]

theorem join_dist : dist (g * f) (h * u) ≤ dist g h + dist f u := by
  simpa only [shift_left, shift_right] using dist_triangle (g*f) (h*f) (h*u)

@[simp] theorem end_dist : dist (g * h⁻¹) 1 = dist g h := by
  rw [← shift_right _ _ h,inv_mul_cancel_right, one_mul]

theorem swap_dist : dist (g * f) (h * u) = dist (g⁻¹ * h) (f * u⁻¹) := by
  rw [← shift_left _ _ g⁻¹, inv_mul_cancel_left, ← shift_right _ _ u⁻¹,
    ← mul_assoc g⁻¹, mul_inv_cancel_right, dist_comm]

theorem dist_max : dist g h ≤ 2 := by
  rw [dist_repr]
  simpa only [repr_unit,one_add_one_eq_two] using norm_sub_le (reprQ g) (reprQ h)

end KSVacuum.Haar.Forest.Rect
