import KSVacuum.CoverKernelReflectFaces
import KSVacuum.CoverKernelReflectDensity

/-!
# Assembling all faces with half weights on shared planes
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  (A B C : Crossing) (U : Edge N M T → GroupQ)

def latticeProduct (A B C : Crossing) (U : Edge N M T → GroupQ) :=
  ∏ v, faceWeight A U v 1 2 * faceWeight B U v 2 0 * faceWeight C U v 0 1

def sitesByTime (N M T : ℕ) : ZMod T × SpatialSite N M ≃ Vert N M T where
  toFun z := point z.2 z.1
  invFun v := (v.2.2,v.1,v.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem lattice_layers :
    latticeProduct A B C U =
      ∏ t, crossWeight (walls A B) (plane U t) (back U t) * sheetWeight C (plane U t) := by
  rw [latticeProduct,← (sitesByTime N M T).prod_comp,Fintype.prod_prod_type]
  refine prod_congr rfl fun t _ => ?_
  rw [wall_faces,sheet_faces,← prod_mul_distrib]
  rfl

theorem shared_boundary :
    (∏ t, boundary C (plane U t) * boundary C (back U t)) =
      ∏ t, sheetWeight C (plane U t) := by
  simp_rw [back_twist,boundary_twist]
  have h : (∏ t, boundary C (plane U (t+1))) = ∏ t, boundary C (plane U t) :=
    Equiv.prod_comp (Equiv.addRight (1:ZMod T)) (fun t => boundary C (plane U t))
  rw [prod_mul_distrib,h,← sq,← prod_pow]
  exact prod_congr rfl fun _ _ => boundary_sq _ _

theorem lattice_torus : latticeProduct A B C U = torus (bareStep C (walls A B)) U := by
  rw [lattice_layers,prod_mul_distrib,torus]
  simp only [bareStep]
  rw [prod_mul_distrib,shared_boundary,mul_comm]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
