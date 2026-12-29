import KSVacuum.RegularUpperGain
import KSVacuum.RegularUpperCost

/-!
# Absorbing the earlier logarithmic cost in half the failed-tile gain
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

def ShortReady (W : Finset (Σ k : ℕ, Window k)) (r : ℕ) (ρ θ H b : ℝ) : Prop :=
  b ≤ 1 ∧ tilePrice W r H * (log (2 * jumpFactor W ^ r) + Weak.R b) ≤
    tileGain W r ρ θ / 2 * b ^ (-Scales.q)

/-- Uniform in all volumes and all lists using these windows. -/
theorem short_small (W : Finset (Σ k : ℕ, Window k)) (r : ℕ) (H : ℝ)
    (p : 0 < ρ) (q : 0 < θ) : Weak.small (ShortReady W r ρ θ H) := by
  apply (Weak.eventual_tail (half_pos (tileGain_pos W r p q))
    (tilePrice W r H * log (2 * jumpFactor W ^ r)) (tilePrice W r H) 1).mono
  intro b _ u v
  exact ⟨u.le,by simpa only [mul_add,pow_one] using v⟩

namespace GridRun
variable (t : GridRun X Y c B β n) (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0)
  (a : j ≤ i) (b : i ≤ n) (l : i ≤ j + r)

include u s p a b l

theorem short_cost (v : ShortReady W r ρ θ H (z i)) :
    H * (t.level j).sites * log (2/z j) ≤
      tileGain W r ρ θ / 2 * (t.level i).tiles * z i ^ (-Scales.q) := by
  have d := (t.moment_growth u s p a b l H v.1).trans
    (mul_le_mul_of_nonneg_right v.2 (t.level i).tiles_pos.le)
  rwa [mul_right_comm (tileGain W r ρ θ / 2)] at d

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
