import KSVacuum.PinPotential

/-!
# Exact disintegration of the Gibbs weight including the normalizer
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

scoped instance product_nonzero : NeZero (μ.prod ν) := by
  constructor
  intro h
  have z : (μ.prod ν) univ ≠ 0 := by
    rw [← univ_prod_univ,Measure.prod_prod]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  exact z (by rw [h]; rfl)

theorem prob_log (z : I × J) : (f.prob (μ.prod ν)).logp z =
    ((f.reduce ν).prob μ).logp z.1 + ((f.sectionAt z.1).prob ν).logp z.2 := by
  change f.F z - Cube.logIntegral (μ.prod ν) f.F =
    (f.reduce ν).F z.1 - Cube.logIntegral μ (f.reduce ν).F +
    ((f.sectionAt z.1).F z.2 - (f.reduce ν).F z.1)
  rw [f.reduce_log]
  change f.F z - _ = _ - _ + (f.F z - _)
  ring

theorem prob_density (z : I × J) : (f.prob (μ.prod ν)).density z =
    ((f.reduce ν).prob μ).density z.1 * ((f.sectionAt z.1).prob ν).density z.2 := by
  rw [PinLaw.density, f.prob_log,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  rfl

theorem swap_density (z : I × J) : (f.prob (μ.prod ν)).density z =
    (f.swap.prob (ν.prod μ)).density z.swap := by
  change ENNReal.ofReal (exp (f.F z - Cube.logIntegral (μ.prod ν) f.F)) =
    ENNReal.ofReal (exp (f.F z - Cube.logIntegral (ν.prod μ) f.swap.F))
  rw [f.swap_log]

omit [IsFiniteMeasure μ] [NeZero μ] in
theorem cond_log_meas : Measurable (fun z : I × J =>
    ((f.sectionAt z.1).prob ν).logp z.2) :=
  f.meas.sub ((f.reduce ν).meas.comp measurable_fst)

omit [IsFiniteMeasure μ] [NeZero μ] in
theorem cond_meas : Measurable (fun z : I × J =>
    ((f.sectionAt z.1).prob ν).density z.2) :=
  (f.cond_log_meas ν).exp.ennreal_ofReal

def law (f : Potential I) (μ : Measure I) [IsFiniteMeasure μ] [NeZero μ] :=
  μ.withDensity (f.prob μ).density

instance probability (f : Potential I) (μ : Measure I) [IsFiniteMeasure μ] [NeZero μ] :
    IsProbabilityMeasure (f.law μ) where
  measure_univ := by
    rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,PinLaw.mass]

end Potential
end KSVacuum.Bands
