import KSVacuum.CoverKernelFineBonds
import KSVacuum.CoverKernelFineSlice

/-!
# Spatial readout for the physical finite-index measure
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Fin.CommRing
variable {N T : ℕ} [NeZero N] [NeZero T]

def latticeBonds (N T : ℕ) [NeZero N] [NeZero T] :
    Terminal N T ≃ᵐ (Rect.Edge N N T → GroupQ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => GroupQ) (bonds N T)).symm

theorem latticeBonds_law : MeasurePreserving (latticeBonds N T)
    (product probability (Bond N T)) (product probability (Rect.Edge N N T)) := bond_law

omit [NeZero T] in
theorem coord_cast (hn : 0 < N) (u : ℤ) :
    (ZMod.finEquiv N).symm (u : ZMod N) = residue hn u := by
  rw [map_intCast,Fin.ext_iff,Fin.val_intCast]
  rfl

omit [NeZero N] in
theorem time_cast (i : Fin T) : (ZMod.finEquiv T).symm (i.val : ZMod T) = i := by
  rw [map_natCast,Fin.cast_val_eq_self]

theorem read_bonds (hn : 0 < N) (p : Terminal N T) (t : Fin T) :
    read (latticeBonds N T p) t.val = Terminal.spatial hn p t := by
  funext v i
  change reprQ (p ((ZMod.finEquiv T).symm (↑(t.val:ℤ)),
    ((ZMod.finEquiv N).symm (v.1:ZMod N),(ZMod.finEquiv N).symm (v.2:ZMod N)),
    directions (axis i))) = _
  rw [Int.cast_natCast,time_cast,coord_cast hn,coord_cast hn,axis,directions.apply_symm_apply]
  rfl

theorem read_ring (hn : 0 < N) (p : Paths (Config N × Gauge N) T) (t : Fin T) :
    read (latticeBonds N T (ringBonds N T p)) t.val = field hn (p t).1 :=
  read_bonds hn (ringBonds N T p) t

theorem spatial_bonds (hn : 0 < N) (p : Rect.Edge N N T → GroupQ) (t : Fin T) :
    Terminal.spatial hn ((latticeBonds N T).symm p) t = read p t.val := by
  rw [← read_bonds,(latticeBonds N T).apply_symm_apply]

end KSVacuum.Haar.Forest.Rect.Slices
