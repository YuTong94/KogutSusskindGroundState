import KSVacuum.LocalJetResolvent

/-!
# Locality of the principal root and inverse square root of positive matrix families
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

def inverseRootCost (V α c M β B : ℝ) (s n : ℕ) :=
  |2/π| * (pathCost V α c M β B s n + pathCost V α c M β B s n)

def squareRate (α c M β : ℝ) (n : ℕ) := pathRate α c M β n / 8

def squareCost (V α c M β B : ℝ) (s n : ℕ) :=
  productCost V (pathRate α c M β n) B (inverseRootCost V α c M β B s n) s n

theorem inverse_root_cost (hc : 0 < c) (V α M β B : ℝ) (s n : ℕ) :
    0 ≤ inverseRootCost V α c M β B s n := by
  have := path_cost hc V α M β B s n
  unfold inverseRootCost
  positivity

include q e
omit [DecidableEq I] in
theorem square_rate (n : ℕ) : 0 < squareRate α c M β n :=
  div_pos (path_rate q e n).1 (by norm_num)

omit [DecidableEq I] in
include l in
theorem square_cost (n : ℕ) : 0 ≤ squareCost V α c M β B s n :=
  productCost_nonneg (path_rate q e n).1 q.volume l (inverse_root_cost q.center.gap ..) n

include h l hx

theorem inverse_root_test :
    MatrixTest G (pathRate α c M β n) n (inverseRootCost V α c M β B s n) x
      (fun y => (CFC.sqrt (H y))⁻¹) := by
  have t := integrated_resolvent q h e l hx first_path (by fun_prop) (by fun_prop)
    (fun u hu => ⟨le_rfl,pow_le_one₀ hu.1 hu.2⟩)
  have d := integrated_resolvent q h e l hx second_path (by fun_prop) (by fun_prop)
    (fun u hu => ⟨pow_le_one₀ hu.1 hu.2,le_rfl⟩)
  apply ((t.add d).scale (2/π)).congr
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have p := q.definite (ball_subset_closedBall hy)
  rw [root_expansion p,first,second,first_path.eval p,second_path.eval p]

theorem square_test :
    MatrixTest G (squareRate α c M β n) n (squareCost V α c M β B s n) x
      (fun y => CFC.sqrt (H y)) := by
  have t := path_rate q e n
  have u := (h x hx).weaken l t.2 le_rfl le_rfl
  apply (u.product t.1 q.geometry q.volume (inverse_root_test q h e l hx) l
    (inverse_root_cost q.center.gap ..)).congr
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact root_product (q.definite (ball_subset_closedBall hy))

end KSVacuum.Hessian.Coordinates
