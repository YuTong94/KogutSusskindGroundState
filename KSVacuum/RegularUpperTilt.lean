import KSVacuum.RegularUpperMass
import KSVacuum.RegularActionWilson

/-!
# An exponential Wilson moment under the restricted density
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

namespace GridLevel
variable {φ : U.Links → ℝ≥0∞} (h : U.Tracked ρ z G S E φ)
  (p : 0 < α) (b : 0 < z) (u : z ≤ 1) (s : Series.Admissible G α C)
  (q : 0 < γ) (a : Assignment U.D γ J K) (v : MomentReady ρ z)

open RegularAction

def tilt (U : GridLevel X Y c B β) (θ z : ℝ) (x : U.Links) :=
  historyExp (θ * wilson x / z)

theorem wilson_continuous (U : GridLevel X Y c B β) :
    Continuous (fun x : U.Links => wilson x) := by
  unfold wilson Folding.squares Folding.face
  fun_prop

theorem tilt_measurable (U : GridLevel X Y c B β) (θ z : ℝ) : Measurable (U.tilt θ z) :=
  ((measurable_const.mul U.wilson_continuous.measurable).div_const z).exp.ennreal_ofReal

theorem tilt_finite (U : GridLevel X Y c B β) (θ z : ℝ) (x : U.Links) :
    U.tilt θ z x ≠ ⊤ := historyExp_ne _

variable (lo : ∀ x ∈ U.good ρ z, θ * wilson x / z - H * U.sites ≤ U.energy G z x)
include h lo

theorem Tracked.tilt_upper :
    (∫⁻ x, U.tilt θ z x * φ x ∂U.haar) ≤ historyExp (S+E + H * U.sites) := by
  have g (x : U.Links) : U.tilt θ z x * φ x ≤ historyExp (S+E + H * U.sites) := by
    by_cases d : x ∈ U.good ρ z
    · refine (mul_le_mul_right (h.interval x d).2 _).trans ?_
      change historyExp (θ * wilson x / z) *
        (historyExp (S+E) * historyExp (-U.energy G z x)) ≤ _
      rw [← historyExp_add,← historyExp_add,historyExp_le]
      linarith only [lo x d]
    rw [h.outside x d,mul_zero]
    exact bot_le
  simpa only [lintegral_const,measure_univ,mul_one] using lintegral_mono (μ := U.haar) g

include p b u s q a v

theorem Tracked.tilt_relative :
    (∫⁻ x, U.tilt θ z x * φ x ∂U.haar) ≤
      historyExp (2*E + (H + upperPrice α C γ J) * U.sites +
        3 * ballPrice ballChart * U.sites * log (2/z)) * ∫⁻ x, φ x ∂U.haar := by
  refine (h.tilt_upper lo).trans (le_trans ?_ (mul_le_mul_right (h.mass_lower p b u s q a v) _))
  rw [← historyExp_add,historyExp_le]
  exact le_of_eq (by ring)

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
