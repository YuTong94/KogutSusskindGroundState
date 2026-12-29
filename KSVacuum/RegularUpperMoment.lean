import KSVacuum.RegularUpperTilt

/-!
# Restricted Wilson moment with constants independent of the periods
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
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

variable {L H R θ D γ J K : ℝ}

open RegularAction

def momentCost (α C γ J H L : ℝ) :=
  2*|L| + |H| + upperPrice α C γ J + 3 * ballPrice ballChart

theorem momentCost_pos (α C γ J H L : ℝ) : 0 < momentCost α C γ J H L := by
  have p := ballPrice_pos ballChart
  have t := upperPrice_nonneg α C γ J
  unfold momentCost
  positivity

namespace GridLevel
variable {φ : U.Links → ℝ≥0∞} (h : U.Tracked ρ z G S E φ)
  (p : 0 < α) (b : 0 < z) (u : z ≤ 1) (s : Series.Admissible G α C)
  (q : 0 < γ) (a : Assignment U.D γ J K) (v : MomentReady ρ z)
  (lo : ∀ x ∈ U.good ρ z, θ * wilson x / z - H * U.sites ≤ U.energy G z x)

include h p b u s q a v lo in
theorem Tracked.moment (d : E ≤ L * U.sites) :
    (∫⁻ x, U.tilt θ z x * φ x ∂U.haar) ≤
      historyExp (momentCost α C γ J H L * U.sites * log (2/z)) * ∫⁻ x, φ x ∂U.haar := by
  refine (h.tilt_relative p b u s q a v lo).trans (mul_le_mul_left (historyExp_le.mpr ?_) _)
  have t := upperPrice_nonneg α C γ J
  have c := U.sites_nonneg
  have i := le_mul_of_one_le_right
    (show 0 ≤ (2*|L| + |H| + upperPrice α C γ J) * U.sites by positivity) v.2.2
  unfold momentCost
  linarith only [d,i,mul_le_mul_of_nonneg_right (le_abs_self L) c,
    mul_le_mul_of_nonneg_right (le_abs_self H) c]

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
