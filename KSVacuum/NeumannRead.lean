import KSVacuum.ChartDescent

/-!
# Independent randomization of two matched band readouts
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann


open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable {X Y Z T U : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace T] [MeasurableSpace U]

theorem sample_pair (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (κ : Kernel X T) (η : Kernel Y U) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    (κ ∘ₘ μ).prod (η ∘ₘ ν) = (κ ∥ₖ η) ∘ₘ μ.prod ν := by
  have e : Kernel.const Unit (μ.prod ν) = Kernel.const Unit μ ×ₖ Kernel.const Unit ν := by
    ext1
    rw [Kernel.prod_apply]
    rfl
  rw [Measure.comp_eq_comp_const_apply, Measure.comp_eq_comp_const_apply,
    Measure.comp_eq_comp_const_apply, e, Kernel.parallelComp_comp_prod, Kernel.prod_apply]

theorem sample_le (κ : Kernel X T) {μ ν : Measure X} {D : ℝ}
    (h : discount D • μ ≤ ν) :
    discount D • (κ ∘ₘ μ) ≤ κ ∘ₘ ν := by
  rw [← Measure.comp_smul]
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _)]
  exact lintegral_mono' h le_rfl

theorem independent_readout {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (κ : Kernel X T) (η : Kernel Y U) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {τ : Measure (X × Y)} {D : ℝ} (h : discount D • μ.prod ν ≤ τ) :
    discount D • (κ ∘ₘ μ).prod (η ∘ₘ ν) ≤ (κ ∥ₖ η) ∘ₘ τ := by
  rw [sample_pair]
  exact sample_le _ h

def gaugeRead (ρ : Measure Z) (f : X × Z → T) :=
  (Kernel.id ×ₖ Kernel.const X ρ).map f

end KSVacuum.Neumann
