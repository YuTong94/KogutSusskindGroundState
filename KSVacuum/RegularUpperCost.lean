import KSVacuum.RegularUpperGrowth

/-!
# The earlier exponential-moment cost per terminal tile
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

def tilePrice (W : Finset (Σ k : ℕ, Window k)) (r : ℕ) (H : ℝ) :=
  |H| * (4 * 8^3 * (jumpFactor W ^ r)^3)

theorem tilePrice_nonneg (W : Finset (Σ k : ℕ, Window k)) (r : ℕ) (H : ℝ) :
    0 ≤ tilePrice W r H := by
  have := jumpFactor_pos W
  unfold tilePrice
  positivity

namespace GridRun
variable (t : GridRun X Y c B β n) (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0)
  (a : j ≤ i) (b : i ≤ n) (l : i ≤ j + r)

include u s p a b l

theorem sites_growth :
    (t.level j).sites ≤ 4 * 8^3 * (jumpFactor W ^ r)^3 * (t.level i).tiles := by
  have d := t.positive s p (a.trans b)
  have e := t.positive s p b
  have v := (t.level i).sites_pos
  apply le_of_mul_le_mul_right _ (pow_pos d 3)
  refine (t.volume s p (a.trans b) b).trans ?_
  calc
    _ ≤ 4 * ((t.level i).sites * (jumpFactor W ^ r * z j)^3) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ e.le (t.spacing_growth u s p a b l) _) v.le) (by norm_num)
    _ = _ := by rw [GridLevel.tiles]; ring

theorem log_growth : log (2/z j) ≤ log (2 * jumpFactor W ^ r) + Weak.R (z i) := by
  have d := t.positive s p (a.trans b)
  have e := t.positive s p b
  have g := jumpFactor_pos W
  rw [Weak.R,one_div,log_inv,← sub_eq_add_neg,← log_div (by positivity) e.ne']
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ d e,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.spacing_growth u s p a b l) (by norm_num)

theorem moment_growth (H : ℝ) (v : z i ≤ 1) :
    H * (t.level j).sites * log (2/z j) ≤
      tilePrice W r H * (log (2 * jumpFactor W ^ r) + Weak.R (z i)) * (t.level i).tiles := by
  have d := t.positive s p (a.trans b)
  have vj := (t.level j).sites_pos
  have m := log_nonneg ((one_le_div d).mpr ((t.growing s p a b).trans (v.trans one_le_two)))
  have w := (t.level i).tiles_pos
  have y := jumpFactor_pos W
  calc
    _ ≤ |H| * (4 * 8^3 * (jumpFactor W ^ r)^3 * (t.level i).tiles) *
        (log (2 * jumpFactor W ^ r) + Weak.R (z i)) :=
      mul_le_mul (mul_le_mul (le_abs_self H) (t.sites_growth u s p a b l) vj.le
        (abs_nonneg H)) (t.log_growth u s p a b l) m (by positivity)
    _ = _ := by unfold tilePrice; ring

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
