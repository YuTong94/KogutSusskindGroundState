import KSVacuum.RectBulkTheorem

/-!
# Absorbing the regular restriction error into a fourth-order bound per child site
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Real

def siteCost (D a : ℝ) := 1 + 6 * (82 * |D| + 4 * |Scales.constant (a^2/4) 4|)

theorem siteCost_pos (D a : ℝ) : 0 < siteCost D a := by
  unfold siteCost
  positivity

theorem volume_loss {D a z : ℝ} (ha : 0 < a) (hz : 0 < z)
    {d v : ℕ} (e : d ≤ 6*v) :
    82*(d*D)*z^4 + 4*d*Scales.tail (a^2/4) z ≤ siteCost D a * v * z^4 := by
  have y : (d : ℝ) ≤ 6*v := by exact_mod_cast e
  have t := Scales.tail_le (by positivity : 0 < a^2/4) hz 4
  let S := Scales.constant (a^2/4) 4
  have l := t.trans (mul_le_mul_of_nonneg_right (le_abs_self S) (by positivity : 0 ≤ z^4))
  have q : 0 ≤ 82 * |D| + 4 * |S| := by positivity
  calc
    _ ≤ 82*(d*|D|)*z^4 + 4*d*(|S| * z^4) := by
      gcongr
      exact le_abs_self _
    _ = (82 * |D| + 4 * |S|) * d * z^4 := by ring
    _ ≤ (82 * |D| + 4 * |S|) * (6*v) * z^4 := by gcongr
    _ ≤ _ := by
      unfold siteCost
      dsimp [S]
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) v) (by positivity : 0 ≤ z^4)]

theorem gaussian_log {z : ℝ} (hz : 0 < z) (d : ℕ) :
    log ((√(2*π*z))^d) = d / 2 * log (2*π*z) := by
  rw [log_pow,log_sqrt (by positivity)]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
