import KSVacuum.CoverKernelRectExtend

/-!
# Extracting the finite supporting subword from an arbitrary first step
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace MicroSlice.Tile.Local.Cuts

variable {n N L : ℕ}

/-- The first word on a tile can start at any signed retained knot,
including an offset crossing the seam of the microscopic torus. -/
theorem subword (P : Partition n N L) (o : ℤ) (w : ℕ) :
    ∃ A, ∃ u : Cuts n A w, (∀ i, u.t i = P.axis.t (o+i)-P.axis.t o) ∧
      (w+1)*n ≤ A+1 ∧ A+1 ≤ (w+1)*(n+1) := by
  let d := P.axis.t (o+((w:ℤ)+1)) - P.axis.t o
  have a : (n:ℤ) ≤ d := (patternOf P).apart (show o < o+((w:ℤ)+1) by omega)
  have l := P.large
  let A := d.toNat - 1
  have e : d = (A:ℤ)+1 := by unfold A; omega
  let u : Cuts n A w := {
    t i := P.axis.t (o+i) - P.axis.t o
    zero := by rw [add_zero,sub_self]
    end_eq := e
    span i := by
      rw [← add_assoc]
      have b := (patternOf P).step (o+i)
      dsimp only [patternOf] at b
      omega }
  have b := (patternOf P).distance o (w+1)
  dsimp only [patternOf] at b
  rw [Nat.cast_add,Nat.cast_one] at b
  change d ∈ Set.Icc _ _ at b
  rw [e] at b
  refine ⟨A,u,fun _ => rfl,?_,?_⟩
  · rw [mul_comm]
    exact_mod_cast b.1
  rw [mul_comm]
  exact_mod_cast b.2

end MicroSlice.Tile.Local.Cuts

end KSVacuum.Haar.Forest.Rect.Mesh
