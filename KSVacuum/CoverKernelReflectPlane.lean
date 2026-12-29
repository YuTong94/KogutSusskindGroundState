import KSVacuum.CoverKernelReflectFrame
import KSVacuum.CoverKernelReflectBond

/-!
# Within-plane factors and their gauge invariance
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M : ℕ} (H : Crossing) (A : Layer N M) (x : SpatialSite N M) (i j : Axis)
  (g : Frames N M)

def elbow (A : Layer N M) (x : SpatialSite N M) (i j : Axis) :=
  A (x,i) * A (x+spatialStep i,j)

theorem elbow_twist : elbow (twist g A) x i j =
    g x * elbow A x i j * (g (x+spatialStep i+spatialStep j))⁻¹ := by
  unfold twist elbow
  group

variable [NeZero N] [NeZero M]

def sheetWeight (H : Crossing) (A : Layer N M) :=
  ∏ x, H (elbow A x .x .y) (elbow A x .y .x)

theorem sheet_continuous : Continuous (sheetWeight (N := N) (M := M) H) := by
  apply continuous_finsetProd
  intro y _
  exact H.kernel.continuous.comp (show Continuous (fun U : Layer N M =>
    (elbow U y .x .y,elbow U y .y .x)) by unfold elbow; fun_prop)

theorem sheet_nonneg : 0 ≤ sheetWeight H A :=
  prod_nonneg fun _ _ => H.kernel.nonneg _ _

theorem sheet_twist : sheetWeight H (twist g A) = sheetWeight H A := by
  apply prod_congr rfl
  intro y _
  rw [elbow_twist,elbow_twist,add_right_comm y (spatialStep .y),H.right,H.left]

def boundary (H : Crossing) (A : Layer N M) := √(sheetWeight H A)

theorem boundary_sq : boundary H A ^ 2 = sheetWeight H A :=
  sq_sqrt (sheet_nonneg H A)

theorem boundary_twist : boundary H (twist g A) = boundary H A := by
  rw [boundary,boundary,sheet_twist]

theorem boundary_continuous : Continuous (boundary (N := N) (M := M) H) :=
  (sheet_continuous H).sqrt

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
