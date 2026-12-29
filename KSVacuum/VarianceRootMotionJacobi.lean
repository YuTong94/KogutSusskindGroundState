import KSVacuum.VarianceRootMotionChart
import KSVacuum.VarianceRootMotionCurve
import KSVacuum.VarianceRootDiagonal

/-!
# Exterior control of the diagonal representatives of the log Jacobian
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} {G : Hessian.Grid I} {i j k a : I}
  {α β γ η B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : I → ℝ} {f g : (I → ℝ) → ℝ}
  {H K P Q : Mat I}
  (p : 0 < α) (q : 0 < β) (l : α ≤ β)
variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)
variable {c : ℝ} {U W : (I → ℝ) → Mat I}
  (u : ChartPair G γ c M V d R L β B a S α D U W)
  (hx : x ∈ closedBall 0 (R/2)) (hx' : x ∈ closedBall 0 (R/2/2))


def chartRowRate (γ c M β : ℝ) := directRate γ c M β 9 / 2 / 2

def chartRowCost (V γ c M β B R : ℝ) (d : ℕ) :=
  maxCharge V γ c M β B R d 8 * price V (directRate γ c M β 9 / 2) d

def diagonalChangeRate (V γ c M β B R α : ℝ) (d : ℕ) :=
  min (movementRate γ c M α / 2)
    (stableRate (chartRowRate γ c M β) (chartRowCost V γ c M β B R d) (2 * rootCost V γ c M d))

def diagonalChange (V γ c M β B R D : ℝ) (d : ℕ) :=
  |(1/2:ℝ)| * logChange V γ c M D d +
    curveChange V (chartRowRate γ c M β) (chartRowCost V γ c M β B R d)
      (2 * rootCost V γ c M d) (squareChange V γ c M D d) (jacobianChange V γ c M β B D R d) d

attribute [local irreducible] directRate maxCharge movementRate jacobianChange squareChange
  logChange rootCost stableRate

namespace ChartPair
include u

theorem row_rate : 0 < chartRowRate γ c M β :=
  half_pos (half_pos (direct_rate u.first u.rate 9))

theorem row_cost : 0 ≤ chartRowCost V γ c M β B R d :=
  mul_nonneg (max_charge u.first u.rate u.price 8)
    (price_nonneg u.first.volume (half_pos (direct_rate u.first u.rate 9)) d)

theorem lower_cost : 0 ≤ 2 * rootCost V γ c M d :=
  mul_nonneg zero_le_two (u.first.center.rootCost_nonneg u.first.volume d)

theorem diagonal_rate : 0 < diagonalChangeRate V γ c M β B R α d :=
  lt_min (half_pos u.positive) (stable_positive u.row_rate u.row_cost u.lower_cost)

theorem rows {F : (I → ℝ) → Mat I} (h : MatrixTest G (directRate γ c M β 9/2) 8
    (maxCharge V γ c M β B R d 8) x F) :
    G.Bound (chartRowRate γ c M β) (chartRowCost V γ c M β B R d) (F x) :=
  u.first.geometry.bound u.first.volume (half_pos (direct_rate u.first u.rate 9))
    (max_charge u.first u.rate u.price 8) (fun i j => (h i j).value)

variable [DecidableEq I]
include hx'

theorem diagonal (i : I) :
    |chartEntry U i x - chartEntry W i x| ≤
      diagonalChange V γ c M β B R D d * depthWeight G (diagonalChangeRate V γ c M β B R α d) a S i := by
  have hx : x ∈ closedBall 0 (R/2) :=
    closedBall_subset_closedBall (half_le_self (half_pos u.radius).le) hx'
  have t := u.interior hx
  let η := diagonalChangeRate V γ c M β B R α d
  have t₀ : η ≤ movementRate γ c M α / 2 := min_le_left ..
  have t₁ := t₀.trans (half_le_self u.positive.le)
  have l := (u.logarithm hx).weaken t₁ le_rfl
  have b := (u.principal hx).weaken t₁ le_rfl
  have h := (u.derivative hx').weaken t₀ le_rfl
  have a₀ := (forward_test u.first u.control u.rate u.price t).smooth.differentiableAt (by simp)
  have a₁ := (forward_test u.second u.control' u.rate u.price t).smooth.differentiableAt (by simp)
  have z := b.correction u.diagonal_rate u.row_rate u.first.geometry u.first.volume
    u.row_cost u.lower_cost h (min_le_right ..)
    (u.rows (principal_test u.first u.control u.rate u.price t))
    (u.rows (principal_test u.second u.control' u.rate u.price t))
    (u.rows (differential_test u.first u.control u.rate u.price t))
    (u.rows (differential_test u.second u.control' u.rate u.price t))
    (fun _ ht => blend_lower u.first u.small t a₀ ht)
    (fun _ ht => blend_lower u.second u.small t a₁ ht)
  have e := ((l.scale (t := 1/2) le_rfl).add z).entry i i
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at e
  exact e

end ChartPair

end KSVacuum.Perturbed.Variance.Roots
