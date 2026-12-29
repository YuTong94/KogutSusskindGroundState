import KSVacuum.CoverKernelRectWord

/-!
# Projecting nested retained intervals to actual microscopic offsets
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace MicroSlice.Tile.Local.Cuts

variable {n N L : ℕ} [NeZero L] (P : Partition n N L)

theorem span_congr {x y : ℤ} (e : (x:ZMod L) = (y:ZMod L)) (w : ℕ) :
    P.axis.t (x+w) - P.axis.t x = P.axis.t (y+w) - P.axis.t y := by
  have b : Function.Periodic (fun j => P.axis.t (j+w) - P.axis.t j) (L:ℤ) := by
    intro j
    dsimp only
    rw [add_right_comm,P.periodic.knot,P.periodic.knot,add_sub_add_right_eq_sub]
  have h := periodic_value b x
  rw [e] at h
  exact h.symm.trans (periodic_value b y)

theorem inclusion (x y : ℤ) (r s w : ℕ)
    (e : (x:ZMod L) = (y:ZMod L) + ↑r) (h : r+w ≤ s) :
    ∃ d : ℕ, (P.axis.t x:ZMod N) = (P.axis.t y:ZMod N)+↑d ∧
      (d:ℤ) + (P.axis.t (x+w) - P.axis.t x) ≤ P.axis.t (y+s) - P.axis.t y := by
  have t : Monotone P.axis.t := by
    apply monotone_int_of_le_succ
    intro i
    have := (P.axis.span i).1
    omega
  have b : (x:ZMod L) = ((y+r:ℤ):ZMod L) := by rw [Int.cast_add,Int.cast_natCast,e]
  let d := (P.axis.t (y+r) - P.axis.t y).toNat
  have u : (d:ℤ) = P.axis.t (y+r) - P.axis.t y :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (t (by omega)))
  refine ⟨d,?_,?_⟩
  · rw [← P.base_cast x,b,P.base_cast,← Int.cast_natCast d,u,Int.cast_sub]
    abel
  rw [u,span_congr P b w]
  have := t (show y+r+w ≤ y+s by omega)
  omega

end MicroSlice.Tile.Local.Cuts

end KSVacuum.Haar.Forest.Rect.Mesh
