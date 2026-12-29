import KSVacuum.RegularUpperMass
import KSVacuum.RegularUpperNormalize

/-!
# Lower bound on the full partition function from the regular microscopic list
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
variable {φ : U.Links → ℝ≥0∞}

def InitialEstimate (U : GridLevel X Y c B β) (ρ z : ℝ) (G : Entries) (R H : ℝ)
    (φ : U.Links → ℝ≥0∞) :=
  ∀ x ∈ U.good ρ z, φ x ≠ ⊤ ∧ 0 < (φ x).toReal ∧
    |log (φ x).toReal - (R - U.energy G z x)| ≤ H * U.sites * z ^ 4

theorem InitialEstimate.tracked (h : U.InitialEstimate ρ z G R H φ) (m : Measurable φ) :
    U.Tracked ρ z G R (H * U.sites * z^4) ((U.good ρ z).indicator φ) := by
  refine ⟨m.indicator (good_closed ..).measurableSet,fun _ g => Set.indicator_of_notMem g _,
    fun x g => ?_⟩
  obtain ⟨f,t,k⟩ := h x g
  rw [Set.indicator_of_mem g]
  exact history_interval f t k

variable (h : U.InitialEstimate ρ z G R H φ) (m : Measurable φ)
  (p : 0 < α) (b : 0 < z) (u : z ≤ 1) (s : Series.Admissible G α C)
  (q : 0 < γ) (a : Assignment U.D γ J K) (v : MomentReady ρ z)
include h m p b u s q a v

theorem InitialEstimate.partition_lower :
    historyExp (R - H * U.sites * z^4 - upperPrice α C γ J * U.sites +
      -(3 * ballPrice ballChart) * U.sites * log (2/z)) ≤ U.partition φ := by
  refine ((h.tracked m).mass_lower p b u s q a v).trans ?_
  rw [lintegral_indicator (good_closed ..).measurableSet]
  exact setLIntegral_le_lintegral _ _

theorem InitialEstimate.mass (e : 0 ≤ H) :
    historyExp (R - (H + upperPrice α C γ J + 3 * ballPrice ballChart) *
      U.sites * log (2/z)) ≤ U.partition φ := by
  refine le_trans (historyExp_le.mpr ?_) (h.partition_lower m p b u s q a v)
  have n := U.sites_nonneg
  have t := upperPrice_nonneg α C γ J
  have f := le_mul_of_one_le_right (show 0 ≤ (H + upperPrice α C γ J) * U.sites
    by positivity) v.2.2
  have g := mul_le_of_le_one_right (mul_nonneg e n) (pow_le_one₀ b.le u (n := 4))
  linarith only [f,g]

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
