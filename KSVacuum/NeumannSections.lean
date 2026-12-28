import KSVacuum.NeumannTwoCenters

/-!
# Integration and lower bounds by disintegration over a pin box
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable [Fintype I]

namespace Box
variable (B : Box I) (U : Fn I) {A : Set (I → ℝ)}

def sectionMass (A : Set (I → ℝ)) (x : Pins p → ℝ) : ℝ≥0∞ :=
  (B.given p U x) ((join p x) ⁻¹' A)

theorem section_measurable (ha : MeasurableSet A) : Measurable (B.sectionMass p U A) :=
  Kernel.measurable_kernel_prodMk_left (κ := B.given p U) ((Neumann.split p).symm.measurable ha)

theorem by_pins (ha : MeasurableSet A) :
    B.law U A = ∫⁻ x, B.sectionMass p U A x ∂(B.law U).map (project p) := by
  have hs := (Neumann.split p).symm.measurable ha
  have v := Measure.map_apply (μ := B.law U) (Neumann.split p).measurable hs
  rw [disintegrate, Measure.compProd_apply hs] at v
  have e : (Neumann.split p) ⁻¹' ((Neumann.split p).symm ⁻¹' A) = A := by ext; simp
  rw [e] at v
  exact v.symm

theorem by_samples (ha : MeasurableSet A) :
    B.law U A = ∫⁻ z, B.sectionMass p U A (project p z) ∂B.law U := by
  rw [B.by_pins p U ha, lintegral_map (B.section_measurable p U ha) (project_measurable p)]

/-- Substitute a smaller marginal, possibly realized on another sample space. -/
theorem pass {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → Pins p → ℝ}
    {b : Ω → ℝ≥0∞} {D : ℝ} (ha : MeasurableSet A) (hf : Measurable f)
    (dom : discount D • ν.map f ≤ (B.law U).map (project p))
    (lower : ∀ᵐ z ∂ν, b z ≤ B.sectionMass p U A (f z)) :
    discount D * (∫⁻ z, b z ∂ν) ≤ B.law U A := by
  rw [B.by_pins p U ha]
  apply le_trans _ (lintegral_mono' dom (le_refl (B.sectionMass p U A)))
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_map (B.section_measurable p U ha) hf]
  exact mul_le_mul_right (lintegral_mono_ae lower) _

end Box

end KSVacuum.Neumann
