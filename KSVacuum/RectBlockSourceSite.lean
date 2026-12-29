import KSVacuum.RectBlockGrowth

/-!
# Aligning the compressed clock and the actual source cell at each child site
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy
variable {k n m l N M T : ℕ}
  (g : Partition k N n) (f : Partition k M m)
  (x y τ : ℤ) (a : Fin 3) (U : Exhaustion.PlaneR)
  (P : Mesh k N M T n m l) (A : Edge N M T → ℍ)
  (i : Fin 3) (v : Vert N M T) (e : Edge n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero k]
  (Q : Mesh k N M (l*k) n m l) (Z : Edge N M (l*k) → ℍ)
  (h : Ordinary Q.east) (d : Ordinary Q.north) (s : ∀ τ, Q.time.axis.t τ = τ*k)
open PeriodicGrid
variable (b : Plane n m) (t : Fin l) (δ β : ℝ) (R : Edge n m l → Color)
  (aβ : 0 < β) (pδ : 0 ≤ δ)
  (m₀ : Mild (b.1,b.2,ZMod.finEquiv l t) δ R)

open Blocking
variable (w : Vert N M (l*k))

omit [NeZero n] [NeZero m] [NeZero N] [NeZero M] in
include s in
theorem time_owner (j : ℕ) (hj : j < k)
    (e : ((w.2.2.val:ℤ):Fin (l*k)) = address k t j) :
    Q.time.owner w.2.2 = ZMod.finEquiv l t := by
  have a := congrArg (ZMod.finEquiv (l*k)) e
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Blocking.address,map_natCast] at a
  have r : Q.time.axis.cell (↑(j+k*t.val):ℤ) = t.val := by
    apply Q.time.axis.cell_eq <;> rw [s] <;> push_cast <;> nlinarith
  rw [a,← Int.cast_natCast,Q.time.owner_cast,r,Int.cast_natCast,
    ← map_natCast (ZMod.finEquiv l),Fin.cast_val_eq_self]

theorem time_index (τ : ℤ) :
    ∃ (t : Fin l) (j : ℕ), j < k ∧ (τ:Fin (l*k)) = address k t j := by
  obtain ⟨⟨t,u⟩,z⟩ := (finProdFinEquiv (m := l) (n := k)).surjective (τ:Fin (l*k))
  exact ⟨t,u.val,u.isLt,z.symm.trans (address_fin t u).symm⟩

include s in
omit [NeZero N] [NeZero M] in
theorem physical_row (j : ℕ) (hj : j < k)
    (e : ((w.2.2.val:ℤ):Fin (l*k)) = address k t j)
    (z : Mild (Q.parentCell w) δ R) (hβ : 0 < β) (bδ : 0 ≤ δ) :
    RowData (data (imaginary R) a) (-t)
      (inCell Q.east.axis Q.north.axis n m (w.1,w.2.1)) β (growthPrice β * δ) := by
  rw [parentCell,time_owner Q s t w j hj e] at z
  exact row_growth a _ t δ β R hβ bδ z

end KSVacuum.Haar.Forest.Rect.Linearized
