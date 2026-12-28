import KSVacuum.DigitScale

/-!
# A grid of mesh 1/(4 S^100) that eventually lies in any fixed chart
-/

noncomputable section
open MeasureTheory
namespace KSVacuum.Initialization
open Cells
variable {S : ℕ} (hS : 2 ≤ S)

def chartGrid : Cells (Fin (grid S+1)) (1/(8*(S:ℝ)^100)) where
  digit x := bin (grid S) (x*S)
  label := (bin_measurable _).comp (measurable_mul_const _)
  centre i := midpoint (grid S) i / S
  ok i := i.val < grid S
  blank := 0
  base := grid_pos hS
  width := by positivity
  close x h := by
    have hp : 0 < S := by omega
    have k := bin_close (grid_pos hS) (x*S) h
    calc
      _ = |x*S - midpoint (grid S) (bin (grid S) (x*S))| / S := by
        rw [show |x*S - midpoint (grid S) (bin (grid S) (x*S))| / S =
          |(x*S - midpoint (grid S) (bin (grid S) (x*S))) / S| by
            rw [abs_div,Nat.abs_cast],sub_div,mul_div_cancel_right₀ _ (by positivity : (S:ℝ) ≠ 0)]
      _ ≤ (1/(8*(grid S:ℝ))) / S := div_le_div_of_nonneg_right k (by positivity)
      _ = _ := by rw [grid,Nat.cast_pow]; field_simp

theorem chart_radius (x : ℝ) (h : |x| < 1/(8*S)) :
    (chartGrid hS).ok ((chartGrid hS).digit x) := by
  have hp : 0 < S := by omega
  apply uniform_radius (grid_pos hS) (x*S)
  rw [abs_mul,Nat.abs_cast]
  apply (mul_lt_mul_of_pos_right h (by positivity : 0 < (S:ℝ))).trans_eq
  field_simp

end KSVacuum.Initialization
