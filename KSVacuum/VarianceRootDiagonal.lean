import KSVacuum.VarianceRootCorrection
import KSVacuum.VarianceRootSpectral

/-!
# Localized diagonal representatives for the full logarithm of the forward determinant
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

def chartEntry (Q : (I → ℝ) → Mat I) (i : I) (x : I → ℝ) :=
  diagonalLog (Q x) (jacD (chart Q) x) i

def diagonalRate (V α c M β B R : ℝ) (k n : ℕ) :=
  min (squareRate α c M β (n+1))
    (jacInvRate V (directRate α c M β (n+1)) (maxCharge V α c M β B R k n)
      (2*rootCost V α c M k) k n / 8)

def diagonalCost (V α c M β B R : ℝ) (k n : ℕ) :=
  |(1/2 : ℝ)| * matrixLogCost V α c M β B k (n+1) +
    curveCost V (directRate α c M β (n+1)) (maxCharge V α c M β B R k n)
      (2*rootCost V α c M k) k n

attribute [local irreducible] pathRate directRate squareRate maxCharge jacInvRate
  matrixLogCost curveCost rootCost

include q p b

omit [DecidableEq I] in
theorem diagonal_rate (n : ℕ) : 0 < diagonalRate V α c M β B R k n := by
  have l := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (q.center.rootCost_nonneg q.volume k)
  have a := curve_range q.volume (direct_rate q p (n+1)) (max_charge q p b n) l k n
  exact lt_min (square_rate q p (n+1)) (div_pos a.1 (by norm_num))

omit [DecidableEq I] in
theorem diagonal_cost (n : ℕ) : 0 ≤ diagonalCost V α c M β B R k n :=
  add_nonneg (mul_nonneg (abs_nonneg _) (matrix_log_cost q p b (n+1)))
    (curve_cost q.volume (direct_rate q p (n+1)) (max_charge q p b n)
      (mul_nonneg (by norm_num) (q.center.rootCost_nonneg q.volume k)) k n)

include h hx s

theorem chart_entry_sum :
    ∑ i, chartEntry Q i x = log |(fderiv ℝ (chart Q) x).det| := by
  have a := (forward_test q h p b hx).smooth.differentiableAt (by simp)
  rw [← jacD_det]
  exact diagonal_sum (q.definite (ball_subset_closedBall hx))
    (fun t ht => unit_of_lower (blend_lower q s hx a ht))

theorem chart_entry_test (i : I) :
    Test x n (attenuate G (diagonalRate V α c M β B R k n) i)
      (diagonalCost V α c M β B R k n) (chartEntry Q i) := by
  have l := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (q.center.rootCost_nonneg q.volume k)
  have u := correction_test q.geometry q.volume (direct_rate q p (n+1)) (max_charge q p b n) l
    (fun _ hy => principal_test q h p b hy)
    (fun _ hy => differential_test q h p b hy)
    (fun _ hy _ ht => blend_lower q s hy
      ((forward_test q h p b hy).smooth.differentiableAt (by simp)) ht) hx i i
  have w := matrix_log_test q p b hx h i i
  rw [attenuate_self,mul_one] at w u
  exact (((w.weaken (min_le_left ..) (Nat.le_succ n) le_rfl).scale (1/2:ℝ)).add
    (u.weaken (min_le_right ..) le_rfl le_rfl))

end KSVacuum.Perturbed.Variance.Roots
