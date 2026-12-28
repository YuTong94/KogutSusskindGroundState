import KSVacuum.NeumannGauges

/-!
# Local readouts of a band after reconstruction from chart variables
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann


open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable {X P Z F Y : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace Z]
  [MeasurableSpace F] [MeasurableSpace Y]

/-- The visible gauges may depend on the coordinate field. It is enough
that their conditional distribution stays fixed. Hidden gauges are allowed. -/
structure Decode (μ : Measure X) (τ : Measure F) (ρ : Measure Z)
    (pin : X → P) (read : F → Y) (f : P × Z → Y) where
  Ω : Type
  [space : MeasurableSpace Ω]
  law : Measure Ω
  [finite : IsFiniteMeasure law]
  visible : X × Ω → Z
  meas : Measurable visible
  constant : ∀ᵐ x ∂μ, MeasurePreserving (fun z => visible (x,z)) law ρ
  field : X × Ω → F
  reconstruct : MeasurePreserving field (μ.prod law) τ
  local_read : ∀ᵐ z ∂μ.prod law, read (field z) = f (pin z.1, visible z)

namespace Decode
attribute [local instance] space finite
variable {μ : Measure X} {τ : Measure F} {ρ : Measure Z} [SFinite ρ]
    {pin : X → P} {read : F → Y} {f : P × Z → Y} (d : Decode μ τ ρ pin read f)

omit [MeasurableSpace P] [MeasurableSpace Y] in
theorem gauge_law :
    MeasurePreserving (fun z => (z.1,d.visible z)) (μ.prod d.law) (μ.prod ρ) := by
  have h := measurable_fst.prodMk d.meas
  refine ⟨h,?_⟩
  ext S hS
  rw [Measure.map_apply h hS, Measure.prod_apply (h hS), Measure.prod_apply hS]
  apply lintegral_congr_ae
  filter_upwards [d.constant] with x hx
  exact hx.measure_preimage ((measurable_const.prodMk measurable_id hS).nullMeasurableSet)

include d in
theorem band [SFinite μ] (hp : Measurable pin) (hr : Measurable read) (hf : Measurable f) :
    τ.map read = ((μ.map pin).prod ρ).map f := by
  have e := ((MeasurePreserving.mk hp (rfl : μ.map pin = _)).prod
    (MeasurePreserving.id ρ)).comp d.gauge_law
  rw [← d.reconstruct.map_eq, ← e.map_eq, Measure.map_map hr d.reconstruct.measurable,
    Measure.map_map hf e.measurable]
  exact Measure.map_congr d.local_read

end Decode

end KSVacuum.Neumann
