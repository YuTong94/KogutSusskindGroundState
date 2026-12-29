import KSVacuum.ArrayChartWeights

/-!
# Integrals of arbitrary nonnegative functions on measurable chart pieces
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)
variable (f : (I → SU2) → (I → SU2))

theorem inverse_integral {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {a : A → B} {b : B → A}
    (ha : MeasurePreserving a μ ν) (hb : Measurable b)
    (hi : ∀ᵐ x ∂μ, b (a x) = x) (hj : ∀ᵐ y ∂ν, a (b y) = y)
    (F : B → ℝ≥0∞) : ∫⁻ y, F y ∂ν = ∫⁻ x, F (a x) ∂μ := by
  have e : ν.map b = μ := by
    rw [← ha.map_eq,Measure.map_map hb ha.measurable,Measure.map_congr (show b ∘ a =ᵐ[μ] id from hi),Measure.map_id]
  apply le_antisymm
  · simpa only [ha.map_eq] using lintegral_map_le F (ha.measurable.aemeasurable (μ := μ))
  have p := lintegral_map_le (fun x => F (a x)) (hb.aemeasurable (μ := ν))
  rw [e] at p
  exact p.trans_eq (lintegral_congr_ae (hj.mono fun _ h => congrArg F h))

def pull (d : ℝ) (g : I → SU2) (S : Set (I → SU2)) := put g ⁻¹' S ∩ coords d I

theorem pull_meas {S : Set (I → SU2)} (hs : MeasurableSet S) :
    MeasurableSet (pull d g S) :=
  ((put_cont g).measurable hs).inter (coords_open _ _).measurableSet

include h

theorem chart_integral {S : Set (I → SU2)} (hs : MeasurableSet S) (p : S ⊆ region d g)
    (F : (I → SU2) → ℝ≥0∞) :
    ∫⁻ y in S, F y ∂Haar.product linkHaar I =
      ∫⁻ x in pull d g S, weight d x * F (put g x) := by
  have a := (product_law h g).restrict_preimage hs
  rw [Measure.restrict_restrict hs,inter_eq_self_of_subset_left p,
    restrict_withDensity ((put_cont g).measurable hs),Measure.restrict_restrict ((put_cont g).measurable hs)] at a
  rw [inverse_integral a (read_cont g).measurable _ _ F,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ weight_meas]
  · rfl
  · exact ae_of_all _ fun x => lt_top_iff_ne_top.mpr (ENNReal.prod_ne_top fun _ _ =>
      ENNReal.ofReal_ne_top)
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem (pull_meas (d := d) g hs)).mono fun x hx => read_put h g x hx.2
  exact (ae_restrict_mem hs).mono fun y hy => put_read g y (p hy)

end KSVacuum.Atlas.ArrayChart
