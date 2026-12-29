import KSVacuum.EllipticPeriodicFormObserved

/-!
# Draft (19) for the actual prescribed datum and its cell matrices on a rectangle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable (fam : Family g f m l N M c B α) (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
variable (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L)
    (x : Plane m l) (d : Fin T) (U F : Data T m l)

theorem Columns.group (Z : Finset (Plane m l)) :
    let S := track h q k c (D.lift F)
    ∑ x ∈ Z, D.assigned h q F x d = cellEnergy k c (zone g f N M L Z) (S d) (S (d-1)) := by
  dsimp only
  rw [← energy_group h q g f Z]
  refine sum_congr rfl fun x _ => ?_
  rw [Columns.assigned,D.evaluate]
  change (cellPair k c _ _ _ _ _).re = _
  rw [cellPair_self,Complex.ofReal_re]

def FaceBounds (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L) (C : ℝ) :=
  ∀ (F : Data T m l) (τ x y : ℤ),
    let U := C * ∑ z ∈ neighbors ((x:ZMod m),(y:ZMod l)), D.assigned h q F z (-(τ:Fin T))
    ‖spatialFace F τ x y‖^2 ≤ U ∧
      ∀ i : Fin 3, i ≠ 2 → ‖timeFace F τ i x y‖^2 ≤ U

include fam hc e in
theorem Columns.trace : FaceBounds D h q (8192*B) := by
  intro F τ x y
  dsimp only
  rw [D.group]
  have r := trace_estimate fam.east fam.north fam.massX fam.massY h q (D.lift F)
    c x y (-(τ:Fin T)) hc e
  exact ⟨(D.spatial_eq h q F τ x y) ▸ r.1,fun i hi => (D.time_eq h q F τ i x y) ▸ r.2 i hi⟩

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
