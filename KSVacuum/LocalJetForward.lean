import KSVacuum.LocalJetMultiply

/-!
# The forward quadratic chart as a spatially localized vector function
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
open scoped MatrixOrder
variable [DecidableEq I] {c M R L : ℝ} {a b : ℝ → ℝ}
  (q : Family G α c M V s R L H)
  (h : ∀ z ∈ ball 0 R, MatrixTest G β n B z H)
  (e : 0 < β) (l : 0 ≤ B) (hx : x ∈ ball 0 R)

def directRate (α c M β : ℝ) (n : ℕ) := squareRate α c M β n / 2

def mapCost (V α c M β B R : ℝ) (s n : ℕ) :=
  productCost V (squareRate α c M β n) (squareCost V α c M β B s n) (R+1) s n

include q e
omit [DecidableEq I] in
theorem direct_rate (n : ℕ) : 0 < directRate α c M β n :=
  half_pos (square_rate q e n)

omit [DecidableEq I] in
include l in
theorem map_cost (n : ℕ) : 0 ≤ mapCost V α c M β B R s n :=
  productCost_nonneg (square_rate q e n) q.volume (square_cost q e l n)
    (add_nonneg q.radius zero_le_one) n

include h l hx in
theorem forward_test :
    VectorTest G (directRate α c M β n) n (mapCost V α c M β B R s n) x (chart H) := by
  have v := square_rate q e n
  have r := mem_closedBall_zero_iff.mp (ball_subset_closedBall hx)
  exact (square_test q h e l hx).mulVec v q.geometry q.volume (coordinate_test v r n)
    (square_cost q e l n) (add_nonneg q.radius zero_le_one)

end KSVacuum.Hessian.Coordinates
