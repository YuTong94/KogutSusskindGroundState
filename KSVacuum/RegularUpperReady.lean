import KSVacuum.RegularUpperVolume
import KSVacuum.VarianceSymmetryHistoryLog

/-!
# One volume-independent condition for the lower mass estimate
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

def ballChart : ℝ := Classical.choose link_box

theorem ballChart_spec : LinkBox ballChart := Classical.choose_spec link_box

def MomentReady (ρ z : ℝ) : Prop :=
  linkMargin ρ z ∧ √z ≤ 3 * ballChart ∧ 1 ≤ log (2/z)

theorem moment_small (p : 0 < ρ) : Weak.small (MomentReady ρ) := by
  have q := ballChart_spec.pos
  apply ((linkMargin_small p).and ((power_small (show (0:ℝ) < 1/2 by norm_num) 1
    (show 0 < 3 * ballChart by positivity)).and (Weak.log_large 1))).mono
  rintro z a _ ⟨g,x,b⟩
  rw [one_mul,← sqrt_eq_rpow] at x
  refine ⟨g,x,((le_max_left 1 1).trans b).trans ?_⟩
  exact log_le_log (one_div_pos.mpr a) (div_le_div_of_nonneg_right one_le_two a.le)

namespace GridLevel
variable (U : GridLevel X Y c B β)

theorem sites_nonneg : 0 ≤ U.sites := Nat.cast_nonneg _

def smallLinks (z : ℝ) := linkBall U.N U.M U.T (√z)

theorem smallLinks_measurable (z : ℝ) : MeasurableSet (U.smallLinks z) :=
  (linkBall_closed _).measurableSet

theorem smallLinks_good (v : MomentReady ρ z) : U.smallLinks z ⊆ U.good ρ z := v.1.inside

theorem smallLinks_mass (v : MomentReady ρ z) (b : 0 < z) :
    historyExp (-(3 * ballPrice ballChart) * U.sites * log (2/z)) ≤ U.haar (U.smallLinks z) := by
  have d := linkBall_lower U.N U.M U.T ballChart_spec b v.2.1 v.2.2
  exact (ENNReal.ofReal_le_ofReal d).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
