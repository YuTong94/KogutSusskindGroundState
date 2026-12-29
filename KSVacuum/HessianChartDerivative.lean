import KSVacuum.HessianChartBasis

/-!
# Derivative identities in the variables used by the finite cube theorem
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}

theorem derivative (h : DifferentiableAt ℝ f x) :
    HasFDerivAt f (dual (force f x)) x := by
  have e : dual (force f x) = fderiv ℝ f x := by
    ext u
    exact linear_sum _ _
  rw [e]
  exact h.hasFDerivAt

theorem symmetric (h : ContDiffAt ℝ 2 f x) : (matrix f x).IsHermitian := by
  have q := h.isSymmSndFDerivAt (by simp)
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,matrix,Matrix.of_apply]
  exact q _ _

theorem derivative_force (h : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (force f) (linear (matrix f x)) x := by
  have t : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine hasFDerivAt_pi'.mpr fun i => ?_
  let a := ContinuousLinearMap.apply ℝ ℝ (axis i)
  have e : a.comp (fderiv ℝ (fderiv ℝ f) x) =
      (ContinuousLinearMap.proj i).comp (linear (matrix f x)) := by
    ext v
    exact (matrix_apply _ _ _ _).symm
  rw [← e]
  exact a.hasFDerivAt.comp x t.hasFDerivAt

end KSVacuum.Hessian.Coordinates
