import KSVacuum.CoverKernelThermalFaces
import KSVacuum.WeakTerminalFields

/-!
# The spatial and time-like plaquettes of the terminal coordinates
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal Quaternion
namespace KSVacuum.Weak.TerminalChart

open Haar Physical PW.Micro Haar.Forest.Rect Haar.Forest.Rect.Mesh Slices

open Fin.CommRing
variable {L n : ℕ} [NeZero L] [NeZero n] (hl : 0 < L)
  (U : Terminal L n) (t : Fin n) (v : Site) (i : Axis)

def corner (L : ℕ) (t : Fin n) (v : Site) : Vert L L n :=
  (v.1,v.2,ZMod.finEquiv n t)

omit [NeZero L] in
theorem corner_space :
    corner L t v + step (Slices.axis i) = corner L t (move v i 1) := by
  cases i <;> simp [corner,step,Slices.axis,directions,move]

omit [NeZero L] in
theorem corner_time :
    corner L t v + step 2 = corner L (finRotate n t) v := by
  simp [corner,step,finRotate_apply]

theorem corner_cover (x : Vert L L n) : ∃ t : Fin n, ∃ v : Site, corner L t v = x := by
  obtain ⟨x,y,t⟩ := x
  exact ⟨(ZMod.finEquiv n).symm t,(x.val,y.val),by simp [corner]⟩

theorem corner_link :
    reprQ (latticeBonds L n U (corner L t v,Slices.axis i)) = Terminal.spatial hl U t v i := by
  change reprQ (U ((ZMod.finEquiv n).symm (ZMod.finEquiv n t),spatialSiteEquiv L (v.1,v.2),
    directions (directions.symm (some i)))) = _
  rw [RingEquiv.symm_apply_apply,spatial_cast hl,directions.apply_symm_apply]
  rfl

theorem corner_bridge :
    reprQ (latticeBonds L n U (corner L t v,2)) = reprQ (U (t,Physical.lattice hl v,none)) := by
  change reprQ (U ((ZMod.finEquiv n).symm (ZMod.finEquiv n t),spatialSiteEquiv L (v.1,v.2),
    none)) = _
  rw [RingEquiv.symm_apply_apply,spatial_cast hl]

theorem space_angle :
    angle (latticeBonds L n U) (corner L t v) (Slices.axis .x) (Slices.axis .y) =
      roundDistance (plaquette (Terminal.spatial hl U t) v) := by
  rw [angle,geodesic_round,map_mul,inv_repr,map_mul,map_mul,corner_space,corner_space,
    corner_link hl,corner_link hl,corner_link hl,corner_link hl]
  rfl

theorem mixed_angle :
    angle (latticeBonds L n U) (corner L t v) (Slices.axis i) 2 =
      roundDistance (mixedFace (Terminal.spatial hl U t) (Terminal.spatial hl U (finRotate n t))
        (fun w => reprQ (U (t,Physical.lattice hl w,none))) v i) := by
  rw [angle,geodesic_round,map_mul,inv_repr,map_mul,map_mul,corner_space,corner_time,
    corner_link hl,corner_link hl,corner_bridge hl,corner_bridge hl]
  rfl

end KSVacuum.Weak.TerminalChart
