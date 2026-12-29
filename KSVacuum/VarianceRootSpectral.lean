import KSVacuum.VarianceRootCurve

/-!
# Locality of the subtracted resolvent formula for the diagonal matrix logarithm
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
variable (q : Family G α c M V k R L Q)
  (h : ∀ z ∈ ball 0 R, MatrixTest G β (n+1) B z Q)
  (p : 0 < β) (b : 0 ≤ B) (hx : x ∈ ball 0 R) (s : Small V α c M k L R)

def matrixLogCost (V α c M β B : ℝ) (k n : ℕ) :=
  productCost V (pathRate α c M β n) (B+1) (pathCost V α c M β B k n) k n

include q p b

omit [DecidableEq I] in
theorem matrix_log_cost (n : ℕ) : 0 ≤ matrixLogCost V α c M β B k n :=
  productCost_nonneg (path_rate q p n).1 q.volume (add_nonneg b zero_le_one)
    (path_cost q.center.gap ..) n

include hx in
theorem matrix_log_test (a : ∀ z ∈ ball 0 R, MatrixTest G β n B z Q) :
    MatrixTest G (squareRate α c M β n) n (matrixLogCost V α c M β B k n) x
      (fun y => cfc log (Q y)) := by
  have t := integrated_resolvent q a p b hx Hessian.segment (by fun_prop) (by fun_prop)
    (fun u hu => ⟨hu.2,sub_le_self _ hu.1⟩)
  have d := matrix_difference (a x hx) (MatrixTest.unit G β n x)
  have l := path_rate q p n
  have e := add_nonneg b zero_le_one
  apply ((d.weaken e l.2 le_rfl le_rfl).product l.1 q.geometry q.volume t e
    (path_cost q.center.gap ..)).congr
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  have u := q.definite (ball_subset_closedBall hz)
  rw [log_product u,Hessian.segment.eval u]

def maxCharge (V α c M β B R : ℝ) (k n : ℕ) :=
  max (squareCost V α c M β B k (n+1)) (mapCost V α c M β B R k (n+1))

omit [DecidableEq I] in
theorem max_charge (n : ℕ) : 0 ≤ maxCharge V α c M β B R k n :=
  (square_cost q p b (n+1)).trans (le_max_left ..)

include h hx

theorem principal_test :
    MatrixTest G (directRate α c M β (n+1)/2) n (maxCharge V α c M β B R k n) x
      (fun y => CFC.sqrt (Q y)) := by
  have a := square_rate q p (n+1)
  exact (square_test q h p b hx).weaken (square_cost q p b (n+1))
    (by unfold directRate; linarith) (Nat.le_succ n) (le_max_left ..)

theorem differential_test :
    MatrixTest G (directRate α c M β (n+1)/2) n (maxCharge V α c M β B R k n) x
      (jacD (chart Q)) :=
  (forward_test q h p b hx).jacobian.weaken (map_cost q p b (n+1))
    le_rfl le_rfl (le_max_right ..)

end KSVacuum.Perturbed.Variance.Roots
