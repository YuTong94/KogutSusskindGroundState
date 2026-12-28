import KSVacuum.PinChainRule

/-!
# The price of a regular child given both pin groups

Integration over all remaining labels produces exactly one factor
equal to the conditional probability of the test.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

namespace Potential

variable (f : Potential (I × J))
    (μ : Measure I) [IsFiniteMeasure μ] [NeZero μ]
    (ν : Measure J) [IsFiniteMeasure ν] [NeZero ν]

variable {A : Set (I × J)}

def chance (A : Set (I × J)) (i : I) :=
  ∫⁻ j, A.indicator (fun z => ((f.sectionAt z.1).prob ν).density z.2) (i,j) ∂ν

theorem chance_meas (h : MeasurableSet A) : Measurable (f.chance ν A) :=
  ((f.cond_meas ν).indicator h).lintegral_prod_right'

theorem chance_eq (h : MeasurableSet A) (i : I) :
    f.chance ν A i = ((f.sectionAt i).law ν) ((fun j => (i,j)) ⁻¹' A) := by
  have m : MeasurableSet ((fun j => (i,j)) ⁻¹' A) := (measurable_const (a := i) |>.prodMk (measurable_id (α := J))) h
  rw [law,withDensity_apply _ m,← lintegral_indicator m]
  apply lintegral_congr
  intro j
  by_cases a : (i,j) ∈ A
  · rw [indicator_of_mem a,indicator_of_mem (show j ∈ (fun y => (i,y)) ⁻¹' A from a)]
  rw [indicator_of_notMem a,indicator_of_notMem (show j ∉ (fun y => (i,y)) ⁻¹' A from a)]

theorem chance_le (h : MeasurableSet A) (i : I) : f.chance ν A i ≤ 1 := by
  rw [f.chance_eq ν h]
  exact prob_le_one

theorem chance_formula (h : MeasurableSet A) (i : I) :
    (∫⁻ j, A.indicator (f.prob (μ.prod ν)).density (i,j) ∂ν) =
      ((f.reduce ν).prob μ).density i * f.chance ν A i := by
  have m : Measurable (fun j => A.indicator
      (fun z => ((f.sectionAt z.1).prob ν).density z.2) (i,j)) :=
    ((f.cond_meas ν).indicator h).comp (measurable_const.prodMk measurable_id)
  rw [chance,← lintegral_const_mul _ m]
  apply lintegral_congr
  intro j
  by_cases a : (i,j) ∈ A
  · rw [indicator_of_mem a,indicator_of_mem a, f.prob_density]
  rw [indicator_of_notMem a,indicator_of_notMem a,mul_zero]

theorem accepted (h : MeasurableSet A) :
    MeasurePreserving Prod.fst ((f.law (μ.prod ν)).restrict A)
      (μ.withDensity fun i => ((f.reduce ν).prob μ).density i * f.chance ν A i) := by
  rw [law,restrict_withDensity h,← withDensity_indicator h]
  exact TimeRing.forget_aux ((f.prob (μ.prod ν)).borel.indicator h)
    (ae_of_all _ (f.chance_formula μ ν h))

end Potential
end KSVacuum.Bands
