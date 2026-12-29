import KSVacuum.ArrayChartGlobal

/-!
# Fubini on a measurable branch in either coordinate order
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} {S : Set (A × B)} {F : A × B → ℝ≥0∞}

def along (S : Set (A × B)) (a : A) := (fun b => (a,b)) ⁻¹' S
def across (S : Set (A × B)) (b : B) := (fun a => (a,b)) ⁻¹' S

theorem along_meas (hs : MeasurableSet S) (a : A) : MeasurableSet (along S a) :=
  measurable_prodMk_left hs

theorem across_meas (hs : MeasurableSet S) (b : B) : MeasurableSet (across S b) :=
  measurable_prodMk_right hs

theorem along_integral [SFinite ν] (hs : MeasurableSet S)
    (hF : AEMeasurable F ((μ.prod ν).restrict S)) :
    (∫⁻ p in S, F p ∂μ.prod ν) = ∫⁻ a, ∫⁻ b in along S a, F (a,b) ∂ν ∂μ := by
  rw [← lintegral_indicator hs,lintegral_prod _ ((aemeasurable_indicator_iff hs).mpr hF)]
  apply lintegral_congr
  intro a
  rw [← lintegral_indicator (along_meas hs a)]
  rfl

theorem across_integral [SFinite μ] [SFinite ν] (hs : MeasurableSet S)
    (hF : AEMeasurable F ((μ.prod ν).restrict S)) :
    (∫⁻ p in S, F p ∂μ.prod ν) = ∫⁻ b, ∫⁻ a in across S b, F (a,b) ∂μ ∂ν := by
  rw [← lintegral_indicator hs,lintegral_prod_symm _ ((aemeasurable_indicator_iff hs).mpr hF)]
  apply lintegral_congr
  intro b
  rw [← lintegral_indicator (across_meas hs b)]
  rfl

end KSVacuum.Atlas.ArrayChart
