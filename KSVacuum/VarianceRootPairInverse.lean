import KSVacuum.VarianceRootMotionAverage
import KSVacuum.VarianceRootMotionBack

/-!
# Uniform inverse displacement in the physical Morse coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Perturbed.Radial
variable {I J : Type} [Fintype I] [DecidableEq I] {G : Hessian.Grid (I × Fin 3)}
  {a i : I × Fin 3} {α β γ η ξ c A B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : Space I} {f g : Space I → ℝ}
  (p : 0 < ξ) (z₀ : PotentialPair G γ c M V d R L β B a S α A C f g)
  (pairs : ∀ i j : I × Fin 3, i.1 = j.1 → G.d i j = 0)


def comparisonRadius (V γ c M R L : ℝ) (d : ℕ) :=
  innerScale V γ c (2*M) (R/2) (2*L) d

def inverseChangeRate (V γ c M β B R α : ℝ) (d : ℕ) :=
  min (movementRate γ c (2*M) α) (transformRate V γ c M β B R d / 2)

def inverseChange (V γ c M β B R A C : ℝ) (d : ℕ) :=
  transformPrice V γ c M β B R d * price V (transformRate V γ c M β B R d) d *
    movementCost V γ c (2*M) (averageChange V β B A C d) (R/2) d

attribute [local irreducible] transformPrice transformRate movementCost averageChange movementRate

namespace PotentialPair
include z₀

omit [DecidableEq I] in
theorem comparison_positive : 0 < comparisonRadius V γ c M R L d :=
  inner_positive z₀.charts.first z₀.charts.radius

theorem inverse_rate : 0 < inverseChangeRate V γ c M β B R α d :=
  lt_min z₀.charts.positive (half_pos (z₀.first.chart_bounds z₀.radius z₀.small z₀.rate z₀.control).rate)

theorem inverse_cost : 0 ≤ inverseChange V γ c M β B R A C d := by
  have t := z₀.first.chart_bounds z₀.radius z₀.small z₀.rate z₀.control
  exact mul_nonneg (mul_nonneg t.inverseSize (Hessian.price_nonneg z₀.first.family.volume t.rate d))
    z₀.charts.charge

variable (hx : x ∈ closedBall 0 (comparisonRadius V γ c M R L d))
include hx

theorem inside :
    inverseField R f x ∈ ball 0 (R/2) ∧ inverseField R g x ∈ ball 0 (R/2) ∧
      inverseField R g x ∈ closedBall 0 (R/2/2/2) := by
  have q := z₀.charts
  refine ⟨(backward_image q.first q.small q.radius hx).1,
    (backward_image q.second q.small q.radius hx).1,?_⟩
  rw [show R/2/2/2 = R/2/4 by ring]
  exact (backward_zone q.second q.small q.radius hx).2

omit [DecidableEq I] in
theorem clip : truncate (clipRadius V γ c M R d) x = x := by
  have t : 0 < clipRadius V γ c M R d := z₀.charts.first.cutScale_pos z₀.charts.radius
  exact truncate_id t _ ((mem_closedBall_zero_iff.mp hx).trans inner_le)

theorem inverse_change (i : I × Fin 3) :
    |inverseField R f x i - inverseField R g x i| ≤
      inverseChange V γ c M β B R A C d * depthWeight G (inverseChangeRate V γ c M β B R α d) a S i := by
  have q := z₀.charts
  have t := z₀.first.chart_bounds z₀.radius z₀.small z₀.rate z₀.control
  apply inverse_difference z₀.inverse_rate t.rate q.first q.second q.small q.radius hx
    q.charge (min_le_right ..) t.inverse _ i
  intro y hy j
  exact (q.chart_value hy j).trans
    (mul_le_mul_of_nonneg_left (depth_mono (min_le_left ..) a S j) q.charge)

end PotentialPair

end KSVacuum.Perturbed.Variance.Roots
