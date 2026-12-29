import KSVacuum.LocalJetForward
import KSVacuum.HessianChartInvertible

/-!
# Spatial estimates for the Jacobian matrix of a vector map
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)
variable {H K : (I → ℝ) → Mat I} {u v : I → ℝ}

open Matrix
variable [DecidableEq I]

def jacD (F : (I → ℝ) → I → ℝ) (x : I → ℝ) : Mat I :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

theorem jacD_axis (F : (I → ℝ) → I → ℝ) (x : I → ℝ) (i j : I) :
    jacD F x i j = (fderiv ℝ F x (axis j)) i := by
  rw [jacD,LinearMap.toMatrix'_apply]
  have u : (Pi.single j 1 : I → ℝ) = axis j := by ext k; simp [axis_at,Pi.single_apply]
  rw [u]
  rfl

theorem jacD_linear (F : (I → ℝ) → I → ℝ) (x : I → ℝ) :
    linear (jacD F x) = fderiv ℝ F x := by
  ext y i
  rw [linear_apply]
  simp only [mulVec,dotProduct,jacD_axis]
  exact linear_sum ((ContinuousLinearMap.proj i).comp (fderiv ℝ F x)) y

theorem jacD_det (F : (I → ℝ) → I → ℝ) (x : I → ℝ) :
    (jacD F x).det = (fderiv ℝ F x).det := by
  rw [jacD,LinearMap.det_toMatrix']

theorem jacD_entry (a : DifferentiableAt ℝ F x) (i j : I) :
    jacD F x i j = grad j (fun y => F y i) x := by
  have d := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).hasFDerivAt.comp x
    a.hasFDerivAt
  have l : fderiv ℝ (fun y => F y i) x =
      (ContinuousLinearMap.proj i).comp (fderiv ℝ F x) := d.fderiv
  rw [jacD_axis,grad,l]
  rfl

theorem VectorTest.jacobian (a : VectorTest G α (n+1) B x F) :
    MatrixTest G (α/2) n B x (jacD F) := by
  intro i j
  apply ((a i).separate j).congr
  filter_upwards [(a.smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y hy
  exact jacD_entry (hy.differentiableAt (by simp)) i j

end KSVacuum.Hessian.Coordinates
