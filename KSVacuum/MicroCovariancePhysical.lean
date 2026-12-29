import KSVacuum.MicroCovarianceEnergy
import KSVacuum.MicroCovarianceRows
import KSVacuum.MicroCovarianceSlices
import KSVacuum.CoverKernelMicroOrder

/-!
# Microscopic source symmetries at all five orders
-/

noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical Physical.PW.Micro MicroEuler
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r c S δ : ℝ} {U : Edge N M T → GroupQ}

variable (w : Slab r S c) (d : δ ≤ S)
include w d

omit [NeZero T] in
theorem rootOrder_gauge (j : ℕ) (U : Edge N M T → GroupQ) (H : Vert N M T → GroupQ)
    (x : Vert N M T) (h : Curvature U δ) :
    rootOrder r c U j x = rootOrder r c (changeFrame U H) j x := by
  have k := slice_tube w d h x.2.2
  cases j with
  | zero =>
    rw [rootOrder,rootOrder,energyAt,energyAt,plane_frame,back_frame,FrameShift.root _ k]
    simp [onPlane]
  | succ j =>
    simp only [rootOrder]
    rw [plane_frame,back_frame,FrameShift.profile _ k]
    simp [onPlane]

omit [NeZero T] in
theorem rootOrder_shift (j : ℕ) (U : Edge N M T → GroupQ) (x z : Vert N M T)
    (h : Curvature U δ) :
    rootOrder r c (fun e => U (e.1+z,e.2)) j x = rootOrder r c U j (x+z) := by
  have k := slice_tube w d h (x.2.2 + z.2.2)
  cases j with
  | zero =>
    rw [rootOrder,rootOrder,energyAt,energyAt,plane_shift,back_shift,FrameShift.root _ k]
    rfl
  | succ j =>
    simp only [rootOrder]
    rw [plane_shift,back_shift,FrameShift.profile _ k]
    rfl

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
