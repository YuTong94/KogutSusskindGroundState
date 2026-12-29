import KSVacuum.ArrayChartCover

/-!
# Haar area formula on any injective regular Borel branch
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)
variable (f : (I → SU2) → (I → SU2))
variable {S : Set (I → SU2)}

theorem area (hs : MeasurableSet S) (a : ∀ u ∈ S, Regular f u)
    (e : InjOn f S) (F : (I → SU2) → ℝ≥0∞) :
    (∫⁻ v in f '' S, F v ∂Haar.product linkHaar I) =
      ∫⁻ u in S, ENNReal.ofReal (jacobian f u) * F (f u) ∂Haar.product linkHaar I := by
  obtain ⟨d,h⟩ := link_box
  obtain ⟨g,s,w,p,u⟩ := cover h f hs a
  have l i : s i ⊆ S := (u i).2.1
  have t (i) : MeasurableSet (f '' s i) :=
    (u i).1.image_of_continuousOn_injOn
      (fun x hx => (a _ (l i hx)).continuous.continuousWithinAt) (e.mono (l i))
  rw [← w,image_iUnion,lintegral_iUnion t (pieces_image f p l e),
    lintegral_iUnion (fun i => (u i).1) p]
  exact tsum_congr fun i =>
    substitute h (g i) f (u i).2.2.1 (u i).2.2.2 (u i).1 (t i)
      (fun x hx => a x (l i hx)) (e.mono (l i)) F

end KSVacuum.Atlas.ArrayChart
