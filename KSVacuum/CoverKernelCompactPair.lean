import KSVacuum.CoverKernelFineLayout
import KSVacuum.CoverKernelFineBack

/-!
# Recovery of endpoint configurations from the two central time slices
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical Physical.PW.Micro TimeRing Slices
open Fin.CommRing

namespace MicroSlice
variable {N T l k : ℕ} [NeZero N] [NeZero T]

theorem flattened (e : T = l*(k+1)) (z : Projection.Fine N l k) (i : Fin l) :
    plane (flatten N e z) ((i.val*(k+1) : ℕ) : ZMod T) = squareSpatial (z.1 i) := by
  subst T
  let t : Fin (l*(k+1)) := finProdFinEquiv (i,0)
  have f : ZMod.finEquiv (l*(k+1)) t = ((i.val*(k+1) : ℕ) : ZMod (l*(k+1))) := by
    rw [show ZMod.finEquiv _ t = (t.val:ZMod (l*(k+1))) by
      rw [← map_natCast (ZMod.finEquiv _) t.val,Fin.cast_val_eq_self]]
    dsimp only [t]
    simp only [finProdFinEquiv_apply_val,Fin.val_zero,zero_add,Nat.mul_comm]
  rw [← f]
  exact (front_plane ((pack (Config N) (Gauge N) l k).symm z) t).trans
    (congrArg squareSpatial (unpack_plane z i))

theorem decoded (e : T = l*(k+1)) (U : Edge N N T → GroupQ) (i : Fin l) :
    ((flatten N e).symm U).1 i =
      plane U ((i.val*(k+1) : ℕ) : ZMod T) ∘ (spatialEdgeEquiv N).symm := by
  have h := flattened e ((flatten N e).symm U) i
  rw [(flatten N e).apply_symm_apply] at h
  rw [h]
  funext b
  exact (congrArg (((flatten N e).symm U).1 i)
    ((spatialEdgeEquiv N).apply_symm_apply b)).symm

theorem decoded_pair (e : T = 2*(k+1)) (U : Edge N N T → GroupQ) :
    ((flatten N e).symm U).1 0 = plane U 0 ∘ (spatialEdgeEquiv N).symm ∧
    ((flatten N e).symm U).1 1 = plane U ((T/2 : ℕ) : ZMod T) ∘ (spatialEdgeEquiv N).symm := by
  have h : T/2 = k+1 := by omega
  rw [decoded e U,decoded e U,h]
  norm_num

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
