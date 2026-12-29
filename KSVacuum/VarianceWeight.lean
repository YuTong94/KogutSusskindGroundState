import KSVacuum.VarianceTrace

/-!
# The approximate heat solution and its exact differential equation
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def solution (U : Fields I) (z t : ℝ) (x : I → ℝ) := exp (-flow U z t x)
def change (U : Fields I) (z t : ℝ) (x : I → ℝ) := solution U z t x * (-rate U z t x)

theorem solution_pos (U : Fields I) (z t : ℝ) (x : I → ℝ) : 0 < solution U z t x :=
  exp_pos _

theorem solution_deriv (U : Fields I) (z t : ℝ) (x : I → ℝ) :
    HasDerivAt (fun s => solution U z s x) (change U z t x) t :=
  (flow_rate U z t x).neg.exp

theorem Regular.neg (a : Regular p f) : Regular p (fun x => -f x) := by
  simpa only [neg_one_mul] using a.scale (-1)

namespace Data
variable (h : Data p U)
include h

theorem solution_reg (z t : ℝ) : Regular p (solution U z t) := (h.flow_reg z t).exp_neg

theorem change_reg (z t : ℝ) : Regular p (change U z t) :=
  (h.solution_reg z t).mul (h.rate_reg z t).neg

theorem equation (z t : ℝ) (x : I → ℝ) :
    change U z t x + (-z/2)*lap (solution U z t) x =
      -residual U z t x * solution U z t x := by
  unfold change solution
  rw [lap_exp (h.flow_reg z t),residual]
  ring

theorem smooth_flow (z : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (flow U z)) := by
  have a (n m : ℕ) : ContDiff ℝ ∞ (fun v : ℝ × (I → ℝ) => layer U n m v.2) :=
    ((h.layers n) m).smooth.comp contDiff_snd
  unfold Function.uncurry flow order cubic
  fun_prop

theorem smooth_solution (z : ℝ) : ContDiff ℝ ∞ (Function.uncurry (solution U z)) :=
  (h.smooth_flow z).neg.exp

theorem smooth_change (z : ℝ) : ContDiff ℝ ∞ (Function.uncurry (change U z)) := by
  have a (n m : ℕ) : ContDiff ℝ ∞ (fun v : ℝ × (I → ℝ) => layer U n m v.2) :=
    ((h.layers n) m).smooth.comp contDiff_snd
  apply (h.smooth_solution z).mul
  simp only [rate,cubic,velocity,speed]
  fun_prop

end Data

end KSVacuum.Perturbed.Variance
