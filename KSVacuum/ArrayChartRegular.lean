import KSVacuum.ArrayChartGlobal

/-!
# Continuity of a map recovered from its local output log
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)
variable (f : (I → SU2) → (I → SU2))

theorem regular_of_chart (a : DifferentiableAt ℝ (relative g f) 0)
    (b : ∀ᶠ y in 𝓝 0, put (f g) (ArrayChart.read (f g) (f (put g y))) = f (put g y)) :
    Regular f g := by
  obtain ⟨d,h⟩ := link_box
  have e : f ∘ put g =ᶠ[𝓝 0] put (f g) ∘ relative g f := b.mono fun _ l => l.symm
  have t : ContinuousAt (f ∘ put g) 0 := ((put_cont (f g)).continuousAt.comp
    (f := relative g f) a.continuousAt).congr e.symm
  have l : ContinuousAt (f ∘ put g) (ArrayChart.read g g) := by rw [read_same]; exact t
  have w : f =ᶠ[𝓝 g] (f ∘ put g) ∘ ArrayChart.read g := by
    filter_upwards [region_mem h g] with u hu
    exact congrArg f (put_read g u hu).symm
  exact ⟨(l.comp (f := ArrayChart.read g) (read_cont g).continuousAt).congr w.symm,a⟩

theorem inverse_area {S : Set (I → SU2)} (hs : MeasurableSet S) (a : ∀ u ∈ S, Regular f u)
    (e : InjOn f S) (j : ∀ u ∈ S, 0 < jacobian f u)
    (G : (I → SU2) → (I → SU2)) (r : LeftInvOn G f S) (F : (I → SU2) → ℝ≥0∞) :
    (∫⁻ u in S, F u ∂Haar.product linkHaar I) =
      ∫⁻ v in f '' S, ENNReal.ofReal ((jacobian f (G v))⁻¹) * F (G v) ∂Haar.product linkHaar I := by
  rw [area f hs a e]
  apply setLIntegral_congr_fun hs
  intro u hu
  dsimp only
  rw [r hu,← mul_assoc,← ENNReal.ofReal_mul (j u hu).le,mul_inv_cancel₀ (j u hu).ne',
    ENNReal.ofReal_one,one_mul]

end KSVacuum.Atlas.ArrayChart
