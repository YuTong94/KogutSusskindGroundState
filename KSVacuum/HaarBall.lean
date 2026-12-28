import KSVacuum.TerminalAngles
import KSVacuum.HaarClosure

/-!
# A lower bound for the Haar mass of a small chordal ball

We average ambient four-dimensional balls around the unit quaternions.
This avoids a local coordinate formula for Haar volume. The resulting
fourth power is sufficient for the logarithmic cost in §6.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Set
open scoped Quaternion ENNReal
namespace KSVacuum.Haar
local instance : MeasurableSpace ℍ := borel _
local instance : BorelSpace ℍ := ⟨rfl⟩

variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]
  (ν : Measure G) [IsProbabilityMeasure ν] [IsMulLeftInvariant ν] {ρ : G →* ℍ} {r : ℝ}

def cap (ρ : G →* ℍ) (r : ℝ) := {g | ‖ρ g - 1‖ < r}

omit [MeasurableMul₂ G] in
theorem cap_measurable (hm : Measurable ρ) (r : ℝ) : MeasurableSet (cap ρ r) :=
  measurableSet_lt (hm.sub_const 1).norm measurable_const

omit [IsProbabilityMeasure ν] in
private theorem patch (hm : Measurable ρ) (hu : ∀ g, ‖ρ g‖ = 1) (z : ℍ) (r : ℝ) :
    ν {g | dist z (ρ g) < r/2} ≤ ν (cap ρ r) := by
  by_cases he : ∃ g, dist z (ρ g) < r/2
  · obtain ⟨g,hg⟩ := he
    rw [← (measurePreserving_mul_left ν g⁻¹).measure_preimage (cap_measurable hm r).nullMeasurableSet]
    apply measure_mono
    intro h hh
    change ‖ρ (g⁻¹ * h) - 1‖ < r
    rw [← norm_mul_diff (hu g),← map_mul,mul_inv_cancel_left,mul_one,← dist_eq_norm]
    change dist z (ρ h) < r/2 at hh
    linarith [dist_triangle_right (ρ h) (ρ g) z,dist_comm z (ρ h),dist_comm z (ρ g)]
  · rw [show {g | dist z (ρ g) < r/2} = ∅ by ext g; simp [show ¬ _ from fun h => he ⟨g,h⟩],
      measure_empty]
    exact bot_le

private theorem ambient (hm : Measurable ρ) (hu : ∀ g, ‖ρ g‖ = 1)
    (hr : 0 < r) (hr' : r ≤ 1) :
    volume (ball (0:ℍ) (r/2)) ≤ ν (cap ρ r) * volume (ball (0:ℍ) 2) := by
  let A := {p : G × ℍ | dist p.2 (ρ p.1) < r/2}
  have hs : MeasurableSet A :=
    measurableSet_lt (measurable_snd.dist (hm.comp measurable_fst)) measurable_const
  have e : (ν.prod volume) A = volume (ball (0:ℍ) (r/2)) := by
    rw [prod_apply hs]
    have h (g : G) : volume (Prod.mk g ⁻¹' A) = volume (ball (0:ℍ) (r/2)) := by
      change volume (ball (ρ g) (r/2)) = _
      rw [addHaar_ball _ (ρ g) (half_pos hr).le,addHaar_ball _ (0:ℍ) (half_pos hr).le]
    simp_rw [h]
    simp
  rw [← e,prod_apply_symm hs,← setLIntegral_const,← lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro z
  change ν {g | dist z (ρ g) < r/2} ≤ _
  by_cases hz : z ∈ ball (0:ℍ) 2
  · rw [indicator_of_mem hz]
    exact patch ν hm hu z r
  · rw [indicator_of_notMem hz]
    have h : {g | dist z (ρ g) < r/2} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro g hg
      change dist z (ρ g) < r/2 at hg
      apply hz
      rw [mem_ball,dist_zero_right]
      rw [dist_eq_norm] at hg
      linarith [norm_le_norm_sub_add z (ρ g),hu g]
    rw [h,measure_empty]

theorem cap_lower (hm : Measurable ρ) (hu : ∀ g, ‖ρ g‖ = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    (r/4)^4 ≤ ν.real (cap ρ r) := by
  have e := ambient ν hm hu hr hr'
  have hv : 0 < volume.real (ball (0:ℍ) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) measure_ball_lt_top.ne) e
  rw [addHaar_ball _ _ (half_pos hr).le,addHaar_ball _ _ (by norm_num : (0:ℝ) ≤ 2),
    Quaternion.finrank_eq_four] at h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (r/2)^4),
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (2:ℝ)^4)] at h
  apply le_of_mul_le_mul_right _ hv
  unfold Measure.real
  linarith only [h]

end KSVacuum.Haar
