import KSVacuum.WindowFamily
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate matrices of actual first and second Fréchet derivatives
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}

def axis (i : I) : I → ℝ := Pi.single i 1

omit [Fintype I] in
theorem axis_at (i j : I) : axis i j = if j = i then 1 else 0 := by
  simp [axis,Pi.single_apply]

theorem axis_norm (i : I) : ‖axis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rw [axis_at]
  split <;> simp

theorem expand (x : I → ℝ) : ∑ i, x i • axis i = x := by
  ext j
  simp [Finset.sum_apply,axis_at]

theorem linear_sum (f : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    ∑ i, f (axis i) * x i = f x := by
  conv_rhs => rw [← expand x,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

def force (f : (I → ℝ) → ℝ) (x : I → ℝ) (i : I) := fderiv ℝ f x (axis i)

def matrix (f : (I → ℝ) → ℝ) (x : I → ℝ) : Mat I :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ f) x (axis j) (axis i)

theorem matrix_apply (f : (I → ℝ) → ℝ) (x : I → ℝ) (i : I) (v : I → ℝ) :
    act (matrix f x) v i = fderiv ℝ (fderiv ℝ f) x v (axis i) :=
  linear_sum ((fderiv ℝ (fderiv ℝ f) x).flip (axis i)) v

theorem matrix_form (f : (I → ℝ) → ℝ) (x u v : I → ℝ) :
    ∑ i, u i * act (matrix f x) v i = fderiv ℝ (fderiv ℝ f) x v u := by
  simp_rw [matrix_apply,mul_comm (u _)]
  exact linear_sum _ _

end KSVacuum.Hessian.Coordinates
