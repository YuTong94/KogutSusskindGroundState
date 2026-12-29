import KSVacuum.VarianceRootMotionDerivative
import KSVacuum.VarianceRootMotionSquare

/-!
# Exterior control of the varying chart and its derivative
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


structure ChartPair (G : Hessian.Grid I) (γ c M V : ℝ) (d : ℕ) (R L β B : ℝ)
    (a : I) (S : ℕ) (α D : ℝ) (U W : (I → ℝ) → Mat I) : Prop where
  first : Family G γ c M V d R L U
  second : Family G γ c M V d R L W
  radius : 0 < R
  small : Small V γ c M d L R
  rate : 0 < β
  price : 0 ≤ B
  control : ∀ y ∈ ball 0 R, MatrixTest G β 9 B y U
  control' : ∀ y ∈ ball 0 R, MatrixTest G β 9 B y W
  exponent : 0 < α
  change : ∀ y ∈ closedBall 0 (R/2), RowMotion G α a S D (U y) (W y)

variable {c : ℝ} {U W : (I → ℝ) → Mat I}
  (u : ChartPair G γ c M V d R L β B a S α D U W)
  (hx : x ∈ closedBall 0 (R/2)) (hx' : x ∈ closedBall 0 (R/2/2))

def movementRate (γ c M α : ℝ) := min α (decay γ c M / 2)

def movementCost (V γ c M D R : ℝ) (d : ℕ) := squareChange V γ c M D d * R

def jacobianChange (V γ c M β B D R : ℝ) (d : ℕ) :=
  firstLoss V (directRate γ c M β 9) (mapCost V γ c M β B R d 9)
    (movementCost V γ c M D R d) (R/2) d

namespace ChartPair
include u

theorem positive : 0 < movementRate γ c M α :=
  lt_min u.exponent (half_pos u.first.center.range.1)

theorem interior (e : x ∈ closedBall 0 (R/2)) : x ∈ ball 0 R :=
  mem_ball.mpr ((mem_closedBall.mp e).trans_lt (half_lt_self u.radius))

variable [DecidableEq I]

include hx in
theorem principal :
    RowMotion G (movementRate γ c M α) a S (squareChange V γ c M D d)
      (CFC.sqrt (U x)) (CFC.sqrt (W x)) := by
  have h₀ := ball_subset_closedBall (u.interior hx)
  exact ((u.change x hx).weaken (min_le_left ..) le_rfl).square
    u.positive u.first.geometry u.first.volume (u.first.control _ h₀) (u.second.control _ h₀)
    (u.first.definite h₀) (u.second.definite h₀) (min_le_right ..)

include hx in
theorem logarithm :
    RowMotion G (movementRate γ c M α) a S (logChange V γ c M D d)
      (cfc log (U x)) (cfc log (W x)) := by
  have h₀ := ball_subset_closedBall (u.interior hx)
  exact ((u.change x hx).weaken (min_le_left ..) le_rfl).logarithm
    u.positive u.first.geometry u.first.volume (u.first.control _ h₀) (u.second.control _ h₀)
    (u.first.definite h₀) (u.second.definite h₀) (min_le_right ..)

include hx in
theorem chart_value (i : I) :
    |chart U x i - chart W x i| ≤ movementCost V γ c M D R d * depthWeight G (movementRate γ c M α) a S i :=
  ((u.principal hx).bound x i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp (u.interior hx)).le (u.principal hx).nonneg)
    depth_pos.le)

theorem charge : 0 ≤ movementCost V γ c M D R d :=
  mul_nonneg (u.principal (mem_closedBall_self (half_pos u.radius).le)).nonneg u.radius.le

include hx' in
theorem derivative :
    RowMotion G (movementRate γ c M α / 2) a S (jacobianChange V γ c M β B D R d)
      (jacD (chart U) x) (jacD (chart W) x) :=
  jacobian_motion u.positive (direct_rate u.first u.rate 9) u.first.geometry u.first.volume
    (half_pos u.radius) (map_cost u.first u.rate u.price 9) u.charge
    (fun _ h i => (forward_test u.first u.control u.rate u.price (u.interior h) i).mono (by norm_num))
    (fun _ h i => (forward_test u.second u.control' u.rate u.price (u.interior h) i).mono (by norm_num))
    (fun _ h => u.chart_value h) hx'

end ChartPair

end KSVacuum.Perturbed.Variance.Roots
