import KSVacuum.HessianChartTaylor

/-!
# Dimension-independent interpolation on an interior ball
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Metric Real
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y} {x : E}
  {A B R t α : ℝ} {K : ℕ → ℝ} {r : ℕ}

theorem interior_slope (ht : 0 < t) (u : t ≤ R/2) (a : 0 ≤ A) (b : 0 ≤ B)
    (h : ∀ y, ‖y‖ ≤ R → ContDiffAt ℝ 2 f y)
    (s : ∀ y, ‖y‖ ≤ R → ‖f y‖ ≤ A)
    (q : ∀ y, ‖y‖ ≤ R → ‖iteratedFDeriv ℝ 2 f y‖ ≤ B) (p : ‖x‖ ≤ R/2) :
    ‖fderiv ℝ f x‖ ≤ (2*A + B*t*t)/t := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have z : ‖t • v‖ ≤ t := by rw [norm_smul,hv,Real.norm_eq_abs,abs_of_pos ht,mul_one]
  have m (y) (hy : y ∈ closedBall (0:E) t) : ‖x+y‖ ≤ R := by
    rw [mem_closedBall,dist_zero_right] at hy
    exact (norm_add_le _ _).trans (by linarith)
  have e := quadratic_remainder (f := fun y => f (x+y)) b (fun y hy =>
    (h _ (m y hy)).comp y (f := fun y => x+y) (contDiffAt_const.add contDiffAt_id))
    (fun y hy => by rw [iteratedFDeriv_comp_add_left]; exact q _ (m y hy)) z
  rw [fderiv_comp_add_left,add_zero,map_smul] at e
  have d := (norm_sub_le (f (x+t • v)) (f x)).trans
    (add_le_add (s _ (m _ (by rwa [mem_closedBall,dist_zero_right]))) (s _ (by linarith)))
  have g := norm_le_norm_sub_add (t • (fderiv ℝ f x) v) (f (x+t • v) - f x)
  rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at g
  rw [le_div_iff₀ ht]
  linarith only [e,g,d]

end KSVacuum.Hessian.Coordinates
