import KSVacuum.VarianceSymmetryHistoryMass
import Mathlib.Probability.Kernel.Defs

/-!
# The normalized descending full-cube probability kernel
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

variable (h)
open ProbabilityTheory

/-- Draw independent internal gauges and reweight the entire cube, retaining
the value at every child regardless of the child regularity test. -/
def proposal (α A z : ℝ) (G : Entries) (y : V.Links) : Measure U.Links :=
  (ENNReal.ofReal (h.fullMass α A z G y))⁻¹ •
    Measure.map (fun u => h.sample y u)
      ((h.drawMeasure α A).withDensity (fun u => h.sampleJac y u * U.weight G z (h.sample y u)))

def drawLaw (α A ρ z : ℝ) (G : Entries) (y : V.Links) : Measure U.Links :=
  if y ∈ V.good ρ (h.k*z) then h.proposal α A z G y else Measure.dirac 1

variable {h}
include r

theorem HistoryStep.proposal_test (a : y ∈ V.good ρ (h.k*z)) (m : Measurable φ) :
    (∫⁻ x, φ x ∂h.proposal α A z G y) = (ENNReal.ofReal (h.fullMass α A z G y))⁻¹ *
      h.fullSlice α A y (fun x => U.weight G z x * φ x) := by
  obtain ⟨b,d⟩ := r.draw_measurable a
  rw [proposal,lintegral_smul_measure,smul_eq_mul,lintegral_map m b,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun u : h.Draw α A => h.sampleJac y u * U.weight G z (h.sample y u))
      (g := fun u => φ (h.sample y u)) (d.mul (r.measurable.comp b)) (m.comp b)]
  simp only [fullSlice,Pi.mul_apply,mul_assoc]

theorem HistoryStep.drawLaw_measurable : Measurable (h.drawLaw α A ρ z G) := by
  let D := V.good ρ (h.k*z)
  have q : MeasurableSet D := (V.good_closed _ _).measurableSet
  refine measurable_of_restrict_of_restrict_compl q ?_ ?_
  · apply Measure.measurable_of_measurable_coe
    intro T t
    have e : (fun y : D => D.domRestrict (h.drawLaw α A ρ z G) y T) = fun y =>
        (ENNReal.ofReal (h.fullMass α A z G y.val))⁻¹ *
          h.fullSlice α A y.val (fun x => U.weight G z x * T.indicator 1 x) := by
      funext y
      change h.drawLaw α A ρ z G y.val T = _
      rw [drawLaw,ite_eq_left y.property,← lintegral_indicator_one t]
      exact r.proposal_test y.property (measurable_one.indicator t)
    rw [e]
    exact (r.fullMass_measurable.ennreal_ofReal.inv).mul
      (r.fullSlice_measurable (r.measurable.mul (measurable_one.indicator t)))
  have e : Dᶜ.domRestrict (h.drawLaw α A ρ z G) = fun _ => Measure.dirac 1 :=
    funext fun y => ite_eq_right y.property
  rw [e]
  exact measurable_const

def HistoryStep.reference : Kernel V.Links U.Links :=
  ⟨h.drawLaw α A ρ z G,r.drawLaw_measurable⟩

theorem HistoryStep.reference_test (a : y ∈ V.good ρ (h.k*z)) (m : Measurable φ) :
    (∫⁻ x, φ x ∂r.reference y) = (ENNReal.ofReal (h.fullMass α A z G y))⁻¹ *
      h.fullSlice α A y (fun x => U.weight G z x * φ x) := by
  change (∫⁻ x, φ x ∂h.drawLaw α A ρ z G y) = _
  rw [drawLaw,ite_eq_left a]
  exact r.proposal_test a m

instance HistoryStep.reference_markov : IsMarkovKernel r.reference := by
  refine ⟨fun y => ⟨?_⟩⟩
  by_cases a : y ∈ V.good ρ (h.k*z)
  · rw [← lintegral_one,r.reference_test a measurable_const]
    simp only [mul_one]
    rw [r.fullSlice_mass a]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (r.fullMass_pos a)).ne'
      ENNReal.ofReal_ne_top
  change h.drawLaw α A ρ z G y Set.univ = 1
  rw [drawLaw,ite_eq_right a]
  exact measure_univ

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
