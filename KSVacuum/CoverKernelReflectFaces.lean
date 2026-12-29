import KSVacuum.CoverKernelReflectCross

/-!
# Exact three-face decomposition for an arbitrary choice of transfer direction
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M T : ℕ} (A B C : Crossing) (U : Edge N M T → GroupQ)
  (t : ZMod T) (x : SpatialSite N M) (i : Axis)

def faceWeight (H : Crossing) (U : Edge N M T → GroupQ) (v : Vert N M T) (i j : Fin 3) :=
  H (U (v,i) * U (v+step i,j)) (U (v,j) * U (v+step j,i))

theorem face_flip (v : Vert N M T) (r s : Fin 3) :
    faceWeight C U v r s = faceWeight C U v s r := C.flip _ _

def walls (A B : Crossing) : Axis → Crossing
  | .x => B
  | .y => A

theorem plane_face :
    C (plane U t (x,i)) (back U t (x,i)) =
      faceWeight C U (point x t) (axis i) 2 := by
  rw [back,← C.right _ _ (U (point x t + step (axis i),2)),inv_mul_cancel_right,
    faceWeight,← point_time]
  rfl

theorem plane_elbow (j : Axis) : elbow (plane U t) x i j =
    U (point x t,axis i) * U (point x t+step (axis i),axis j) := by
  simp only [elbow,plane,point_space]

variable [NeZero N] [NeZero M]

theorem sheet_faces :
    sheetWeight C (plane U t) = ∏ x, faceWeight C U (point x t) 0 1 := by
  apply prod_congr rfl
  intro y _
  rw [plane_elbow,plane_elbow]
  rfl

theorem wall_faces :
    crossWeight (walls A B) (plane U t) (back U t) =
      ∏ x, faceWeight A U (point x t) 1 2 * faceWeight B U (point x t) 2 0 := by
  rw [crossWeight,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro y _
  have w : (univ : Finset Axis) = {.x,.y} := by decide
  rw [w,prod_insert (by decide),prod_singleton,walls,walls,plane_face,plane_face,
    face_flip B,mul_comm]
  rfl

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
