import KSVacuum.PinWindow

/-!
# Reading reconstructed bands from pins
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

open scoped Potential
variable {U B : Type} [MeasurableSpace U] [MeasurableSpace B]
    [IsFiniteMeasure μ] [NeZero μ] [IsFiniteMeasure ν] [NeZero ν]
    [IsFiniteMeasure ρ] [NeZero ρ] {τ : Measure U}

/-- The decoded field measure can be a subprobability. Suppressing the
unobserved labels commutes with the indicated band projection. -/
structure Reconstruction (μ : Measure I) [IsFiniteMeasure μ] [NeZero μ]
    (ν : Measure J) [IsFiniteMeasure ν] [NeZero ν]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] [NeZero ρ] (τ : Measure U) where
  energy : Potential ((I × J) × Ω)
  test : Set ((I × J) × Ω)
  meas : MeasurableSet test
  decode : ((I × J) × Ω) → U
  push : MeasurePreserving decode
    ((energy.law ((μ.prod ν).prod ρ)).restrict test) τ

namespace Reconstruction
variable (r : Reconstruction μ ν ρ τ)

def pins := r.energy.pins μ ν ρ r.meas

theorem read {b : U → B} (hb : Measurable b) {f : I × J → B} (hf : Measurable f)
    (h : ∀ z ∈ r.test, b (r.decode z) = f z.1) :
    τ.map b = r.pins.law.map f := by
  conv_lhs => rw [← r.push.map_eq,Measure.map_map hb r.push.measurable]
  rw [pins,
    ← (r.energy.pins_preserving μ ν ρ r.meas).map_eq,Measure.map_map hf measurable_fst]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem r.meas] with z e
  exact h z e

end Reconstruction
end KSVacuum.Bands
