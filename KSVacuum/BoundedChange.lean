import KSVacuum.BoundaryReadout

/-!
# Unnormalized change of variables from a reference history law

The map can forget auxiliary reconstruction variables. The effective
action is allowed to depend on all of them.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {Ω T B : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace B]
  {μ : Measure T} {ν : Measure Ω} {C E U V L : ℝ}

structure Change (μ : Measure T) (ν : Measure Ω) (C E : ℝ) where
  decode : T → Ω
  action : T → ℝ
  meas : Measurable action
  bound : ∀ᵐ z ∂μ, |action z| ≤ E
  push : MeasurePreserving decode
    (μ.withDensity fun z => ENNReal.ofReal (exp (C-action z))) ν

namespace Change
variable (d : Change μ ν C E)

def weight (z : T) := exp (C-d.action z)

theorem bounds : ∀ᵐ z ∂μ, d.weight z ∈ Icc (exp (C-E)) (exp (C+E)) := by
  filter_upwards [d.bound] with z h
  exact ⟨exp_le_exp.mpr (by linarith [(abs_le.mp h).2]),
    exp_le_exp.mpr (by linarith [(abs_le.mp h).1])⟩

variable [IsFiniteMeasure μ]

theorem int : Integrable d.weight μ := by
  refine (integrable_const (exp (C+E))).mono'
    ((measurable_const.sub d.meas).exp.aestronglyMeasurable) ?_
  filter_upwards [d.bounds] with z h
  rw [norm_of_nonneg (show 0 ≤ d.weight z from (exp_pos _).le)]
  exact h.2

theorem formula {A : Set Ω} (hA : MeasurableSet A) :
    ν.real A = ∫ z in d.decode ⁻¹' A, d.weight z ∂μ := by
  rw [← d.push.measureReal_preimage hA.nullMeasurableSet,Measure.real,
    withDensity_apply _ (d.push.measurable hA)]
  change (∫⁻ z in d.decode ⁻¹' A, ENNReal.ofReal (d.weight z) ∂μ).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal d.int.integrableOn.integrable
      (ae_of_all _ fun _ => (exp_pos _).le),ENNReal.toReal_ofReal
      (integral_nonneg fun z => show 0 ≤ d.weight z from (exp_pos _).le)]

theorem compare {A : Set Ω} (hA : MeasurableSet A) :
    ν.real A ∈ Icc (exp (C-E) * μ.real (d.decode ⁻¹' A))
      (exp (C+E) * μ.real (d.decode ⁻¹' A)) := by
  rw [d.formula hA]
  have a := ae_restrict_of_ae (s := d.decode ⁻¹' A) d.bounds
  have l := integral_mono_ae (integrable_const (exp (C-E)))
    d.int.integrableOn.integrable (a.mono fun _ h => h.1)
  have u := integral_mono_ae d.int.integrableOn.integrable (integrable_const (exp (C+E)))
    (a.mono fun _ h => h.2)
  simpa only [mem_Icc,setIntegral_const,smul_eq_mul,mul_comm] using And.intro l u

end Change
end KSVacuum.Bands
