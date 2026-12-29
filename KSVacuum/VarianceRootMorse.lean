import KSVacuum.VarianceRootCenter
import KSVacuum.VarianceRootSpatial
import KSVacuum.MorseSpatial
import KSVacuum.MorseSource

/-!
# Diagonal representatives grouped over the three colors of a residual edge
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Perturbed.Radial
variable {I : Type} [Fintype I] [DecidableEq I] {x : Space I} {k n : ℕ}
  {G : Hessian.Grid (I × Fin 3)} {f : Space I → ℝ} {U : Fields (I × Fin 3)}
  {α β B C V c M L R D S : ℝ}
  (t : Well G α c M V R L k f) (hr : 0 < R) (hc : R ≤ cubeSize V α c M L k)
  (p : 0 < β) (h : ∀ x ∈ closedBall 0 R, Spatial G β 11 B x f)
  (pairs : ∀ i j : I × Fin 3, i.1 = j.1 → G.d i j = 0)

def diagBlock (R : ℝ) (f : Space I → ℝ) (i : I) (x : Space I) :=
  ∑ a : Fin 3, chartEntry (averaged R f) (i,a) x

def blockRate (V α c M β B R : ℝ) (k : ℕ) :=
  diagonalRate V α c (2*M) (β/2) (2*B) (R/2) k 8

def blockCost (V α c M β B R : ℝ) (k : ℕ) :=
  3 * diagonalCost V α c (2*M) (β/2) (2*B) (R/2) k 8

attribute [local irreducible] diagonalRate diagonalCost

include t h

omit [DecidableEq I] in
theorem averaged_test :
    ∀ z ∈ ball 0 (R/2), MatrixTest G (β/2) 9 (2*B) z (averaged R f) :=
  fun _ hz => averaged_local t.half hz h

include p hr

omit [DecidableEq I] in
theorem block_range :
    0 < blockRate V α c M β B R k ∧ 0 ≤ blockCost V α c M β B R k := by
  have a : 0 ≤ 2*B := mul_nonneg (by norm_num) (h 0 (mem_closedBall_self hr.le)).pos
  exact ⟨diagonal_rate t.averaged_family (half_pos p) a 8,
    mul_nonneg (by norm_num) (diagonal_cost t.averaged_family (half_pos p) a 8)⟩

theorem log_at_center :
    forwardLog R f 0 = (1/2 : ℝ) * (cfc log (averaged R f 0)).trace := by
  have a : 0 ≤ 2*B := mul_nonneg (by norm_num) (h 0 (mem_closedBall_self hr.le)).pos
  exact log_at_zero t.averaged_family (averaged_test t h) (half_pos p) a (half_pos hr)

include hc

theorem diag_sum (hx : x ∈ ball 0 (R/2)) :
    ∑ i, diagBlock R f i x = forwardLog R f x := by
  have a : 0 ≤ 2*B := mul_nonneg (by norm_num) (h 0 (mem_closedBall_self hr.le)).pos
  have d := chart_entry_sum t.averaged_family (averaged_test t h) (half_pos p) a hx
    (contractions hr.le hc).2
  rw [Fintype.sum_prod_type] at d
  exact d

include pairs in
theorem diag_test (hx : x ∈ ball 0 (R/2)) (i : I) :
    Test x 8 (attenuate G (blockRate V α c M β B R k) (i,0))
      (blockCost V α c M β B R k) (diagBlock R f i) := by
  have a : 0 ≤ 2*B := mul_nonneg (by norm_num) (h 0 (mem_closedBall_self hr.le)).pos
  have r := diagonal_rate t.averaged_family (half_pos p) a 8
  have u (j : Fin 3) := (chart_entry_test t.averaged_family (averaged_test t h)
    (half_pos p) a hx (contractions hr.le hc).2 (i,j)).move r.le (i,0)
  have z (j : Fin 3) : G.d (i,0) (i,j) = 0 := pairs _ _ rfl
  simp only [z,mul_zero,exp_zero,mul_one] at u
  have l := finite_root (S := univ) (F := fun j => chartEntry (averaged R f) (i,j))
    (fun j _ => u j)
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at l
  exact l

end KSVacuum.Perturbed.Variance.Roots
