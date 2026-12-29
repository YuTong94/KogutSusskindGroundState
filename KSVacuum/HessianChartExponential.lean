import KSVacuum.HessianChartInterior

/-!
# A uniform loss of half the decay exponent in one differentiation
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Metric Real
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y} {x : E}
  {A B R t α : ℝ} {K : ℕ → ℝ} {r : ℕ}

def nextCost (A B R : ℝ) := (2*A + B*(R/2)*(R/2))/(R/2)

theorem nextCost_nonneg (a : 0 ≤ A) (b : 0 ≤ B) (hr : 0 < R) :
    0 ≤ nextCost A B R := by unfold nextCost; positivity

theorem derivative_step (hr : 0 < R) (e : 0 ≤ α) (a : 0 ≤ A) (b : 0 ≤ B)
    (h : ∀ y, ‖y‖ ≤ R → ContDiffAt ℝ 2 f y)
    (s : ∀ y, ‖y‖ ≤ R → ‖f y‖ ≤ A * exp (-α))
    (q : ∀ y, ‖y‖ ≤ R → ‖iteratedFDeriv ℝ 2 f y‖ ≤ B) (p : ‖x‖ ≤ R/2) :
    ‖fderiv ℝ f x‖ ≤ nextCost A B R * exp (-(α/2)) := by
  let t := exp (-(α/2))
  have t₀ : 0 < t := exp_pos _
  have t₁ : t ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have d : exp (-α) = t*t := by unfold t; rw [← exp_add]; congr 1; ring
  refine (interior_slope (mul_pos (half_pos hr) t₀) (mul_le_of_le_one_right (half_pos hr).le t₁)
    (mul_nonneg a (exp_pos _).le) b h s q p).trans_eq ?_
  change (2*(A*exp (-α)) + B*(R/2*t)*(R/2*t))/(R/2*t) = nextCost A B R * t
  rw [d,nextCost]
  field_simp

end KSVacuum.Hessian.Coordinates
