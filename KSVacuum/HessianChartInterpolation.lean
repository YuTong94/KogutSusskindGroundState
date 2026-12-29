import KSVacuum.HessianChartExponential

/-!
# Exponential insensitivity of every fixed derivative on a common chart
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Metric Real
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y} {x : E}
  {A B R t α : ℝ} {K : ℕ → ℝ} {r : ℕ}

def interpolated (A R : ℝ) (K : ℕ → ℝ) : ℕ → ℝ
  | 0 => A
  | r+1 => interpolated (nextCost A |K 2| R) (R/2) (fun j => K (j+1)) r

theorem interpolated_nonneg (hr : 0 < R) (a : 0 ≤ A) (K : ℕ → ℝ) (r : ℕ) :
    0 ≤ interpolated A R K r := by
  induction r generalizing A R K with
  | zero => exact a
  | succ r ih => exact ih (half_pos hr) (nextCost_nonneg a (abs_nonneg _) hr) _

theorem interpolate (hr : 0 < R) (e : 0 ≤ α) (a : 0 ≤ A)
    (h : ∀ y, ‖y‖ ≤ R → ∀ j : ℕ, ContDiffAt ℝ j f y)
    (s : ∀ y, ‖y‖ ≤ R → ‖f y‖ ≤ A * exp (-α))
    (q : ∀ y, ‖y‖ ≤ R → ∀ j : ℕ, 0 < j → ‖iteratedFDeriv ℝ j f y‖ ≤ K j) (r : ℕ) :
    ‖iteratedFDeriv ℝ r f 0‖ ≤ interpolated A R K r * exp (-(α/2^r)) := by
  induction r generalizing Y R A K α with
  | zero =>
    rw [norm_iteratedFDeriv_zero,interpolated,pow_zero,div_one]
    exact s _ (by rw [norm_zero]; exact hr.le)
  | succ r ih =>
    have l (y : E) (p : ‖y‖ ≤ R/2) := p.trans (half_le_self hr.le)
    rw [← norm_iteratedFDeriv_fderiv,interpolated,pow_succ',← div_div]
    exact ih (f := fderiv ℝ f) (half_pos hr) (div_nonneg e zero_le_two)
      (nextCost_nonneg a (abs_nonneg _) hr)
      (fun y p j => (h _ (l y p) (j+1)).fderiv_right (by simp))
      (fun _ p => derivative_step hr e a (abs_nonneg _) (fun y hy => h y hy 2)
        s (fun y hy => (q y hy 2 (by norm_num)).trans (le_abs_self _)) p)
      (fun y p j _ => by rw [norm_iteratedFDeriv_fderiv]; exact q _ (l y p) _ (by omega))

end KSVacuum.Hessian.Coordinates
