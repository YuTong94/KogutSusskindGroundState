import KSVacuum.RegularUpperGrowth

/-!
# The gain per failed tile after pulling back through finitely many blocks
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

def tileGain (W : Finset (Σ k : ℕ, Window k)) (r : ℕ) (ρ θ : ℝ) :=
  θ * ρ^2 / (4 * π^2 * jumpFactor W ^ r)

theorem tileGain_pos (W : Finset (Σ k : ℕ, Window k)) (r : ℕ)
    (p : 0 < ρ) (q : 0 < θ) : 0 < tileGain W r ρ θ := by
  have := jumpFactor_pos W
  unfold tileGain
  positivity

theorem threshold_square {b : ℝ} (u : 0 < b) (ρ : ℝ) :
    threshold ρ b ^ 2 / b = ρ^2 * b ^ (-Scales.q) := by
  rw [threshold,mul_pow,mul_div_assoc,← rpow_mul_natCast u.le,
    show -Scales.q = Weak.η * (2:ℕ) - 1 by unfold Scales.q Weak.η; norm_num,rpow_sub_one u.ne']

namespace GridRun
variable (t : GridRun X Y c B β n) (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0)
  (a : j ≤ i) (b : i ≤ n) (l : i ≤ j + r)

include u s p a b l

theorem pulled_gain (hρ : 0 < ρ) (q : 0 < θ) {x : (t.level 0).Links}
    (m : (t.level i).many ρ (z i) (t.historyField i b x)) :
    tileGain W r ρ θ * (t.level i).tiles * z i ^ (-Scales.q) ≤
      θ * wilson (t.historyField j (a.trans b) x) / z j := by
  let D := jumpFactor W ^ r
  let E := wilson (t.historyField j (a.trans b) x)
  have d : 0 < D := pow_pos (jumpFactor_pos W) _
  have e : 0 ≤ E := wilson_nonneg _
  have c := t.positive s p b
  have f : (t.level i).tiles * threshold ρ (z i)^2 ≤ 4*π^2 * (D * E) :=
    (m.cost hρ c).trans (mul_le_mul_of_nonneg_left (t.wilson_growth u a b l x) (by positivity))
  calc
    _ = θ * ((t.level i).tiles * (threshold ρ (z i)^2 / z i)) / (4*π^2*D) := by
      rw [threshold_square c,tileGain]
      unfold D
      ring
    _ = θ * ((t.level i).tiles * threshold ρ (z i)^2) / (4*π^2*D) / z i := by ring
    _ ≤ θ * (4*π^2 * (D * E)) / (4*π^2*D) / z i := by gcongr
    _ = θ * E / z i := by field_simp
    _ ≤ θ * E / z j := div_le_div_of_nonneg_left (mul_nonneg q.le e)
      (t.positive s p (a.trans b)) (t.growing s p a b)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
