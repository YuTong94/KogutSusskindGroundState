import KSVacuum.VarianceSymmetryHistoryKernel
import KSVacuum.VarianceSymmetryHistoryCapture
import KSVacuum.VarianceSymmetryHistoryLog

/-!
# Cancellation of the full-cube normalization on tested child fields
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

namespace GridMove
variable {h : GridMove U V} (r : h.HistoryStep α A ρ z G F S W)
  {φ : U.Links → ℝ≥0∞} {ψ : V.Links → ℝ≥0∞}
  {x : U.Links} {y : V.Links}

open Set
attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian
attribute [local irreducible] cubeRadius freeRadius chargeWidth gridJetRate rootJetBudget

theorem historyExp_zero : historyExp 0 = 1 := by simp [historyExp]

include r

theorem HistoryStep.reference_block (a : y ∈ V.good ρ (h.k*z)) :
    ∀ᵐ x ∂r.reference y, h.P.block x = y := by
  have m : MeasurableSet {x | ¬ h.P.block x = y} :=
    h.P.block_measurable (measurableSet_singleton y).compl
  rw [ae_iff,← lintegral_indicator_one m,r.reference_test a (measurable_one.indicator m)]
  have d (u : h.Draw α A) : h.sample y u ∉ {x | ¬ h.P.block x = y} := fun e => e (r.sample_block a u)
  simp only [fullSlice,indicator_of_notMem (d _),mul_zero,lintegral_zero]

theorem HistoryStep.reference_scaled (a : y ∈ V.good ρ (h.k*z)) (m : Measurable φ) :
    (∫⁻ x in U.good ρ z,
      historyExp (U.energy G z x + log (h.fullMass α A z G y)) * φ x ∂r.reference y) =
      h.promote ρ z φ y := by
  let Z := ENNReal.ofReal (h.fullMass α A z G y)
  have p : Z ≠ 0 := (ENNReal.ofReal_pos.mpr (r.fullMass_pos a)).ne'
  have q : Z ≠ ⊤ := ENNReal.ofReal_ne_top
  have e : historyExp (log (h.fullMass α A z G y)) = Z := by
    rw [historyExp,exp_log (r.fullMass_pos a)]
  have w : Measurable (fun x => historyExp (U.energy G z x) * historyExp
      (log (h.fullMass α A z G y)) * φ x) :=
    ((U.energy_measurable G z).exp.ennreal_ofReal.mul measurable_const).mul m
  have d := (U.good_closed ρ z).measurableSet
  simp_rw [historyExp_add]
  rw [← lintegral_indicator d,r.reference_test a (w.indicator d),r.promote_full a m,
    fullSlice,fullSlice,← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr p)]
  apply lintegral_congr
  intro u
  by_cases b : h.sample y u ∈ U.good ρ z
  · rw [indicator_of_mem b,indicator_of_mem b,e]
    let X := U.energy G z (h.sample y u)
    change Z⁻¹ * (h.sampleJac y u * (historyExp (-X) * (historyExp X * Z * _))) = _
    calc
      _ = (Z⁻¹ * Z) * (historyExp (-X) * historyExp X) *
          (h.sampleJac y u * φ (h.sample y u)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel p q,← historyExp_add,neg_add_cancel,
        historyExp_zero,one_mul,one_mul]
  simp only [indicator_of_notMem b,mul_zero]

theorem HistoryStep.reference_cancel (m : Measurable φ) :
    (∫⁻ y in V.good ρ (h.k*z), ∫⁻ x in U.good ρ z,
      historyExp (U.energy G z x + log (h.fullMass α A z G y)) * φ x
      ∂r.reference y ∂V.haar) =
    ∫⁻ x in U.good ρ z ∩ h.P.block ⁻¹' V.good ρ (h.k*z), φ x ∂U.haar := by
  have d := (V.good_closed ρ (h.k*z)).measurableSet
  have u := (U.good_closed ρ z).measurableSet
  have t := r.promote_test m (ψ := fun _ => 1) measurable_const (fun _ => ENNReal.one_ne_top)
  simp only [one_mul] at t
  refine Eq.trans (setLIntegral_congr_fun d (fun _ a => r.reference_scaled a m)) ?_
  rw [← lintegral_indicator d]
  have e : (V.good ρ (h.k*z)).indicator (h.promote ρ z φ) = h.promote ρ z φ := by
    funext y
    by_cases a : y ∈ V.good ρ (h.k*z)
    · exact indicator_of_mem a _
    exact (indicator_of_notMem a _).trans (promote_outside a).symm
  rw [e,← t,← setLIntegral_indicator u,← lintegral_indicator (h.P.block_measurable d)]
  apply lintegral_congr
  intro x
  by_cases q : h.P.block x ∈ V.good ρ (h.k*z) <;> simp [q]

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
