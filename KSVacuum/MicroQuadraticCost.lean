import KSVacuum.MicroQuadraticPathCost
import KSVacuum.MicroQuadraticSiteCost
import KSVacuum.MicroLocalPoint

/-!
# Uniform estimates for every derivative of the physical local action in angle coordinates
-/

noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical Physical.PW.Micro MicroEuler
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r c S δ : ℝ} {U : Edge N M T → GroupQ}

open MicroEuler.Locality Perturbed.Variance.Roots Atlas

theorem energy_cost (w : Slab r S c) (d : c ≤ r/2) (e : δ ≤ S) :
    ∃ K : ℕ → ℝ, ∀ {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
      (x : Vert N M T) (X : Edge N M T → Color), ‖X‖ ≤ 1 →
      Curvature (shiftedParent 1 X) δ →
      Costed K X (fun Y => energyAt r c (shiftedParent 1 Y) x) := by
  obtain ⟨K,h⟩ := point_cost c
  refine ⟨actionPrice c (mixedComp (routePrice r) K),?_⟩
  intro N M T _ _ _ x X hx u
  have a := h x.2.2 X hx
  have b := point_box w d e u x.2.2
  have j := a.comp (b.orbit_cost w.short.toSmall)
  have m := a.comp (b.motion_cost w.short.toSmall)
  exact action_cost j m c (x.1,x.2.1)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
