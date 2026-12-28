import KSVacuum.ChartDensity

/-!
# Measurability of the actual retained chart
-/

noncomputable section
open Real Set MeasureTheory
open scoped Quaternion
namespace KSVacuum.Weak
open Coordinates
variable {L M : ℕ} {ι : Type*} [Fintype ι] (hl : 0 < L)

theorem smooth_angle (j : ι) (s : Slot hl) :
    ContDiff ℝ 4 (fun z : Space hl ι => angle hl z j s) := by
  let T : Space hl ι →ₗ[ℝ] ℍ :=
    { toFun := fun z => angle hl z j s
      map_add' := by intro u v; ext <;> simp [angle]
      map_smul' := by intro u v; ext <;> simp [angle] }
  exact T.toContinuousLinearMap.contDiff

theorem smooth_spatial (j : ι) : SmoothLinks (fun z => expLinks (spatial hl z j) 1) := by
  have hex : ContDiff ℝ 4 (NormedSpace.exp : ℍ → ℍ) :=
    contDiff_iff_contDiffAt.mpr fun q => (NormedSpace.exp_analytic q).contDiffAt
  intro v i
  simp only [expLinks,one_smul]
  apply hex.comp
  apply ContDiff.const_smul
  unfold spatial branchFill
  by_cases h : Haar.onTree (index hl v,i)
  · simp only [h,↓reduceDIte]; exact contDiff_const
  · simp only [h,↓reduceDIte]; exact smooth_angle hl j _

theorem cont_time (j : ι) (w : ℍ) (v : Site) :
    Continuous (fun z : Space hl ι => timeExp (temporal hl z j) w v) := by
  have h : Continuous (fun z : Space hl ι => temporal hl z j v) := by
    unfold temporal rootFill
    by_cases e : index hl v = origin hl
    · simp only [e,↓reduceDIte]; exact continuous_const
    · simp only [e,↓reduceDIte]; exact (smooth_angle hl j _).continuous
  have hex : ContDiff ℝ 4 (NormedSpace.exp : ℍ → ℍ) :=
    contDiff_iff_contDiffAt.mpr fun q => (NormedSpace.exp_analytic q).contDiffAt
  exact (hex.continuous.comp (h.const_smul (1/2:ℝ))).mul continuous_const

theorem cont_round : Continuous roundDistance :=
  continuous_const.mul (Real.continuous_arccos.comp Quaternion.continuous_re)

theorem domain_measurable (r : Plan L M) (τ : ι → ι) (w : ι → ℍ) (b x : ℝ) :
    MeasurableSet (domain hl r τ w b x) := by
  have hs (j : ι) (v : Site) (i : Axis) := (smooth_spatial hl j v i).continuous
  have ht (j : ι) (v : Site) := cont_time hl j (w j) v
  have e : domain hl r τ w b x =
      {z | principal hl z} ∩ ({z | ∀ j v, roundDistance (plaquette (expLinks
        (spatial hl z j) 1) v) ≤ b^η} ∩ ({z | ∀ j v i, roundDistance (mixedFace
          (expLinks (spatial hl z j) 1) (expLinks (spatial hl z (τ j)) 1)
            (timeExp (temporal hl z j) (w j)) v i) ≤ b^η} ∩
        {z | ∀ j i, ‖r.period Smoothing.profile (expLinks (spatial hl z j) 1) i - 1‖ ≤ x^η})) := by
    ext z
    exact ⟨fun h => ⟨h.1,h.2.spatial,h.2.mixed,h.2.winding⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  rw [e]
  simp only [principal,Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun s =>
    measurableSet_lt (smooth_angle hl j s).continuous.norm.measurable measurable_const)
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun v => ?_
    have h : Continuous (fun z => plaquette (expLinks (spatial hl z j) 1) v) :=
      ((hs j _ _).mul (hs j _ _)).mul ((hs j _ _).mul (hs j _ _)).star
    exact measurableSet_le (cont_round.comp h).measurable measurable_const
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun v => MeasurableSet.iInter fun i => ?_
    have h : Continuous (fun z => mixedFace (expLinks (spatial hl z j) 1)
        (expLinks (spatial hl z (τ j)) 1) (timeExp (temporal hl z j) (w j)) v i) :=
      ((hs j _ _).mul (ht j _)).mul ((ht j _).mul (hs (τ j) _ _)).star
    exact measurableSet_le (cont_round.comp h).measurable measurable_const
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    exact measurableSet_le ((((smooth_spatial hl j).on_period r i).continuous.sub
      continuous_const).norm.measurable) measurable_const

theorem chart_measurable (r : Plan L M) (α δ x : ℝ) {S : Space hl ι → ℝ} (h : Measurable S) :
    Measurable (chartAction hl r α δ x S) := by
  have hp : Measurable (fun z : Space hl ι => sampledPin r α δ x (spatial hl z)) := by
    unfold sampledPin
    apply measurable_const.mul
    exact Finset.measurable_fun_sum _ fun j _ => ((smooth_spatial hl j).on_pin r).continuous.measurable
  have hv : Measurable (volumeCost (ι := ι) hl) := by
    unfold volumeCost
    apply Finset.measurable_fun_sum
    intro j _
    apply Finset.measurable_fun_sum
    intro s _
    have he := (smooth_angle hl j (ι := ι) s).continuous
    exact (Real.measurable_log.comp
      ((continuous_sinc.comp (he.norm.div_const 2)).pow 2).measurable).neg
  exact (h.add hp).add hv

end KSVacuum.Weak
