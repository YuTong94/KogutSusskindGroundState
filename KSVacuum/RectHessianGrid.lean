import KSVacuum.RectHessianResidual
import KSVacuum.WindowFamily
import KSVacuum.RectTensorHessian

/-!
# Grid growth and doubling for the true scalar free coordinates
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset

abbrev Scalar := P.Residual × Fin 3

def location (i : P.Scalar) : Vert n m l := P.address i.1

def multiplicity (k : ℕ) := 9 * (k+1)^3

def code (i : P.Scalar) : Fin (multiplicity k) :=
  Fintype.equivFinOfCardEq (α := LocalLabel k × Fin 3) (by
    simp only [LocalLabel,multiplicity,Fintype.card_prod,Fintype.card_fin]
    ring) (P.number i.1,i.2)

theorem location_surjective : Function.Surjective P.location := by
  intro x
  obtain ⟨e,h⟩ := P.address_surjective x
  exact ⟨(e,0),h⟩

theorem location_injective : Function.Injective (fun i => (P.location i,P.code i)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨l,q⟩ := Prod.mk.inj h
  change P.address i = P.address j at l
  unfold code at q
  obtain ⟨u,r⟩ := Prod.mk.inj ((Fintype.equivFinOfCardEq _).injective q)
  have z := P.place i
  rw [l,u,P.place] at z
  exact Prod.ext (Subtype.ext (Subtype.ext z.symm)) r

def scalarGrid : Hessian.Grid P.Scalar := (Hessian.Grid.torus n m l).pull P.location

theorem volume (r : ℕ) :
    P.scalarGrid.Doubling (2*(r:ℝ)) (multiplicity k*64) ∧
      P.scalarGrid.Growth (multiplicity k*8) 3 :=
  Hessian.Grid.spacetime _ _ P.location_injective P.location_surjective r

theorem window_geometry (α c M₀ : ℝ) :
    let R := Hessian.radius (multiplicity k * 64) α M₀ c
    P.scalarGrid.Growth (multiplicity k*8) 3 ∧
    P.scalarGrid.Doubling (2*(⌈R⌉₊:ℝ)) (multiplicity k*64) ∧ R ≤ 2*(⌈R⌉₊:ℝ) :=
  enough_torus _ _ _ _ _ _ _ _ _ P.location_injective P.location_surjective

end KSVacuum.Haar.Forest.Rect.Mesh
