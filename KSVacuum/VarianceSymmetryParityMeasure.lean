import KSVacuum.VarianceSymmetryParityGeometry
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuity and pointwise uniqueness of finite conditional integrals
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open MeasureTheory.Measure
open scoped ENNReal

section Compact

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  (μ : Measure Y) [IsFiniteMeasure μ]

omit [OpensMeasurableSpace Y] in
theorem compact_test_finite {f : Y → ℝ≥0} (hf : Continuous f) :
    (∫⁻ y, ↑(f y) ∂μ) < ⊤ := by
  obtain ⟨C,h⟩ := isCompact_univ.bddAbove_image hf.continuousOn
  have b (y : Y) : (f y : ℝ≥0∞) ≤ C :=
    ENNReal.coe_le_coe.mpr (h (Set.mem_image_of_mem f (Set.mem_univ y)))
  refine (lintegral_mono b).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

theorem compact_test_continuous {f : X × Y → ℝ≥0} (hf : Continuous f) :
    Continuous (fun x => ∫⁻ y, ↑(f (x,y)) ∂μ) := by
  obtain ⟨C,h⟩ := isCompact_univ.bddAbove_image hf.continuousOn
  have b (x : X) (y : Y) : (f (x,y) : ℝ≥0∞) ≤ C :=
    ENNReal.coe_le_coe.mpr (h (Set.mem_image_of_mem f (Set.mem_univ _)))
  refine continuous_iff_continuousAt.mpr fun x =>
    tendsto_lintegral_filter_of_dominated_convergence (F := fun a y => ↑(f (a,y)))
      (fun _ => ↑C) ?_ ?_ (compact_test_finite μ (f := fun _ => C) continuous_const).ne ?_
  · exact Eventually.of_forall fun a =>
      ((ENNReal.continuous_coe.comp hf).comp (continuous_const.prodMk continuous_id)).measurable
  · exact Eventually.of_forall fun a => ae_of_all _ (b a)
  exact ae_of_all _ fun y =>
    ((ENNReal.continuous_coe.comp hf).comp (continuous_id.prodMk continuous_const)).tendsto x

end Compact

theorem continuous_tests_unique {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {S : Set X} (s : MeasurableSet S) {μ : Measure X}
    [IsFiniteMeasure μ] [IsOpenPosMeasure μ] {f g : X → ℝ≥0∞}
    (a : ContinuousOn f S) (b : ContinuousOn g S)
    (h : ∀ ψ : X → ℝ≥0∞, Measurable ψ → (∀ x, ψ x ≠ ⊤) →
      (∫⁻ x in S, ψ x * f x ∂μ) = ∫⁻ x in S, ψ x * g x ∂μ) :
    Set.EqOn f g (_root_.interior S) := by
  have e : f =ᵐ[μ.restrict S] g := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (a.aemeasurable s) (b.aemeasurable s)
    intro A ha _
    let ψ : X → ℝ≥0∞ := A.indicator (fun _ => 1)
    have p (x) : ψ x ≠ ⊤ := by
      by_cases t : x ∈ A <;> simp [ψ,t]
    have q := h ψ (measurable_const.indicator ha) p
    simp only [ψ] at q
    simp_rw [← Set.indicator_mul_left,one_mul,lintegral_indicator ha] at q
    exact q
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset e)
    isOpen_interior (a.mono interior_subset) (b.mono interior_subset)

end KSVacuum.Haar.Forest.Rect.Mesh
