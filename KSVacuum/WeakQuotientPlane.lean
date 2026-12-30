import KSVacuum.WeakMaxwellCircle
import KSVacuum.CoverKernelFineReadout

/-!
# Horizontal sections of the quotient and first-sheet restriction
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Circle

open Haar
open Weak
variable {N T : ℕ} (hn : 0 < N) (σ : Fin T → Fin T) (O : Twist T)

open scoped Quaternion
open Haar.Forest.Rect Haar.Forest.Rect.TreeChart.Twisted
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow

/-- The quaternion tangents in the cover have half the angular normalization. -/
def plane (A : Data N T) (t : Fin T) : Links :=
  fun v i => Atlas.embed (fun a => A (t,.inl (Coordinates.index hn v,i),a))

theorem plane_add (A B : Data N T) (t : Fin T) :
    plane hn (A+B) t = plane hn A t + plane hn B t := by
  funext v i
  exact map_add Atlas.embed _ _

theorem plane_representative (z : Angles hn T) (t : Fin T) :
    plane hn (representative hn z) t = (1/2:ℝ) • Coordinates.spatial hn z t := by
  funext v i
  exact representative_space hn z t (Coordinates.index hn v,i)

variable [NeZero N] [NeZero T]
theorem unfold_plane (Ω : GroupQ) (A : Data N T) (t : Fin T) (v : Site) (i : Axis) :
    unfoldField Ω (fromCircle A) (t.val,Slices.axis i,v) = plane hn A t v i := by
  rw [unfoldField,sheet_first,turn_one]
  change Atlas.embed (fun a => A ((ZMod.finEquiv T).symm (↑(t.val:ℤ)),
    match directions (Slices.axis i) with
    | some j => .inl (((ZMod.finEquiv N).symm (v.1:ZMod N),
        (ZMod.finEquiv N).symm (v.2:ZMod N)),j)
    | none => .inr ((ZMod.finEquiv N).symm (v.1:ZMod N),
        (ZMod.finEquiv N).symm (v.2:ZMod N)),a)) = _
  rw [Int.cast_natCast,Slices.time_cast,Slices.coord_cast hn,Slices.coord_cast hn,
    Slices.axis,directions.apply_symm_apply]
  rfl

end KSVacuum.QuotientVolume.Circle
