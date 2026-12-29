import KSVacuum.VarianceRootDiagonal

/-!
# The full chart correction vanishes at the minimizing point
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ} {k n : ℕ}
  {G : Hessian.Grid I} {Q : (I → ℝ) → Mat I} {P D : Mat I}
  {F Y : (I → ℝ) → I → ℝ} {α β B C V c M L R t : ℝ}

theorem jac_at_zero (d : DifferentiableAt ℝ (chart Q) 0)
    (a : ∀ i j, DifferentiableAt ℝ (fun y => CFC.sqrt (Q y) i j) 0) :
    jacD (chart Q) 0 = CFC.sqrt (Q 0) := by
  ext i j
  have b (l : I) : DifferentiableAt ℝ (fun y : I → ℝ => y l) 0 := by fun_prop
  have u := HasFDerivAt.fun_sum (u := univ) fun l _ =>
    (a i l).hasFDerivAt.mul (b l).hasFDerivAt
  simp only [Pi.mul_apply] at u
  rw [jacD_entry d]
  simp only [chart,Matrix.mulVec,dotProduct,grad]
  rw [u.fderiv, _root_.sum_apply]
  trans ∑ l, CFC.sqrt (Q 0) i l * axis j l
  · refine sum_congr rfl fun l _ => ?_
    change CFC.sqrt (Q 0) i l * grad j (fun y => y l) 0 +
      0 * (fderiv ℝ (fun y => CFC.sqrt (Q y) i l) 0) (axis j) = _
    rw [coordinate_grad,zero_mul,add_zero]
  simp [axis_at]

theorem chart_entry_zero (d : DifferentiableAt ℝ (chart Q) 0)
    (a : ∀ i j, DifferentiableAt ℝ (fun y => CFC.sqrt (Q y) i j) 0) (i : I) :
    chartEntry Q i 0 = (1/2 : ℝ) * cfc log (Q 0) i i := by
  rw [chartEntry,diagonalLog,jac_at_zero d a]
  simp [logCorrection,Hessian.integral,traceCurve]

theorem log_at_zero (q : Family G α c M V k R L Q)
    (h : ∀ z ∈ ball 0 R, MatrixTest G β n B z Q)
    (p : 0 < β) (b : 0 ≤ B) (r : 0 < R) :
    log |(fderiv ℝ (chart Q) 0).det| = (1/2 : ℝ) * (cfc log (Q 0)).trace := by
  have m := mem_ball_self (x := (0:I → ℝ)) r
  have d := (forward_test q h p b m).smooth.differentiableAt (by simp)
  have a (i j : I) := ((square_test q h p b m) i j).smooth.differentiableAt (by simp)
  rw [← jacD_det,jac_at_zero d a]
  exact sqrt_log (q.definite (ball_subset_closedBall m))

end KSVacuum.Perturbed.Variance.Roots
