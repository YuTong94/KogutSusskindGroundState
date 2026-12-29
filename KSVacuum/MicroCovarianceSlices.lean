import KSVacuum.MicroCovarianceAction
import KSVacuum.CoverKernelMicroEnergy
import KSVacuum.MicroTransportSlab

/-!
# Gauge and translation rules for the actual transported endpoints
-/

noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical Physical.PW.Micro MicroEuler
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r c S δ : ℝ} {U : Edge N M T → GroupQ}

def onPlane (H : Vert N M T → GroupQ) (t : ZMod T) : FrameShift N M :=
  ⟨0,fun x => H (point x t)⟩

def slide (z : Vert N M T) : FrameShift N M :=
  ⟨(z.1,z.2.1),fun _ => 1⟩

section
omit [NeZero N] [NeZero M] [NeZero T]
variable (U : Edge N M T → GroupQ) (H : Vert N M T → GroupQ) (t : ZMod T)

theorem plane_frame : plane (changeFrame U H) t = (onPlane H t).act (plane U t) := by
  funext e
  simp only [plane,changeFrame,tip,FrameShift.act,onPlane,FrameShift.edge_apply,add_zero,point_space]

theorem back_frame : back (changeFrame U H) t = (onPlane H t).act (back U t) := by
  funext e
  simp only [back,changeFrame,tip,FrameShift.act,onPlane,FrameShift.edge_apply,add_zero,
    ← point_space,← point_time,mul_inv_rev,inv_inv]
  simp [mul_assoc]

variable (z : Vert N M T)

theorem point_shift (x : SpatialSite N M) :
    point (x + (z.1,z.2.1)) (t + z.2.2) = point x t + z := rfl

theorem plane_shift :
    plane (fun e => U (e.1+z,e.2)) t = (slide z).act (plane U (t+z.2.2)) := by
  funext e
  simp only [plane,FrameShift.act,slide,FrameShift.edge_apply,point_shift,inv_one,one_mul,mul_one]

theorem back_shift :
    back (fun e => U (e.1+z,e.2)) t = (slide z).act (back U (t+z.2.2)) := by
  funext e
  simp only [back,FrameShift.act,slide,FrameShift.edge_apply,inv_one,one_mul,mul_one,
    add_right_comm t z.2.2 1,point_shift,add_right_comm (point e.1 t) (step (axis e.2)) z]

end

omit [NeZero T] in
theorem slice_tube (w : Slab r S c) (d : δ ≤ S) (h : Curvature U δ) (t : ZMod T) :
    Tube r c (plane U t) (back U t) := by
  refine w.tube ⟨w.time.le,le_rfl⟩ ((pi_norm_le_iff_of_nonneg w.radius.le).mpr fun e => ?_)
  change ‖reprQ (back U t e) - reprQ (plane U t e)‖ ≤ S
  rw [← dist_repr,dist_comm,plane,back,point_time,← shift_right _ _
    (U (point e.1 t + step (axis e.2),2)),inv_mul_cancel_right]
  exact (h.face _ _ _).trans d

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
