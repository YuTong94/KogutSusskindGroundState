import KSVacuum.RootedJetTower

/-!
# Composing lifts on all replicas while keeping the actual intermediate fields
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T n m l k : ℕ} {β E μ C : ℝ}
  (x v : Energy.Lattice) (i a : Series.Slot)
variable {n' m' l' : ℕ} (τ : LiftTower N M T n m l) (σ : LiftTower n m l n' m' l')

def colourProjection (n m l : ℕ) :
    (Edge n m l → ℍ) →ₗ[ℝ] (Edge n m l → Color) where
  toFun := colourField
  map_add' A B := by
    funext e a
    exact colour_add a (A e) (B e)
  map_smul' t A := by
    funext e a
    exact colour_smul a t (A e)

def LiftTower.thenLift : LiftTower N M T n' m' l' where
  pitch := τ.pitch * σ.pitch
  parent := σ.parent ∘ τ.parent
  owner j := σ.owner j ∘ τ.owner j
  lift j := (τ.lift j).comp ((colourProjection _ _ _).comp (σ.lift j))
  projects j x := by rw [Function.comp_apply,τ.projects,σ.projects,Function.comp_apply]
  copies {i j} h Z := by
    change τ.lift j (colourField (σ.lift j _)) = _
    rw [σ.copies h Z]
    exact τ.copies h (colourField (σ.lift i Z))

end KSVacuum.Haar.Forest.Rect.Mesh
