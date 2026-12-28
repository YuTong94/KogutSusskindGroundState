import KSVacuum.PerturbedMoments
import KSVacuum.TiltDerivative

/-!
# Differentiation of the unnormalized moments
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {P : (I → ℝ) → ℝ} {B D : ℝ}
variable (c : Continuous V) (e : ∀ x, |V x| ≤ B) (hz : 0 < z)

omit [DecidableEq I] in
theorem evaluated_derivative (V P : (I → ℝ) → ℝ) (z t : ℝ) (x : I → ℝ) :
    HasDerivAt (fun s => evaluated z V P s x)
      (evaluated z V (fun y => -(P y*V y)) t x) t := by
  have f := ((((hasDerivAt_id' t).mul_const (V x)).const_sub
    (-(∑ j, x j ^ 2)/(2*z))).exp).const_mul (P x)
  unfold evaluated weight
  convert f using 1
  ring

include c e hz

omit [DecidableEq I] in
theorem moment_derivative (d : Continuous P) (p : ∀ x, |P x| ≤ D) (t : ℝ) :
    HasDerivAt (moment z V P) (moment z V (fun x => -(P x*V x)) t) t := by
  classical
  let Y := fun x => -(P x*V x)
  have l : ∀ x, |Y x| ≤ D*B := by
    intro x
    rw [show Y x = _ from rfl,abs_neg,abs_mul]
    exact mul_le_mul (p x) (e x) (abs_nonneg _) ((abs_nonneg _).trans (p x))
  have f : Continuous Y := (d.mul c).neg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=evaluated z V P) (F':=evaluated z V Y)
    (Metric.ball_mem_nhds t (by norm_num : (0:ℝ) < 1))
    (Filter.Eventually.of_forall fun s => (evaluated_continuous c d z s).aestronglyMeasurable)
    (evaluated_integrable c d e p hz t) (evaluated_continuous c f z t).aestronglyMeasurable ?_
    (((zeroPotential I).integrable hz).const_mul (D*B*exp ((|t|+1)*B))) ?_).2
  · refine Filter.Eventually.of_forall fun x s hs => evaluation e l z s (|t|+1) ?_ x
    rw [Metric.mem_ball,Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub s t]
  · exact Filter.Eventually.of_forall fun x s _ => evaluated_derivative V P z s x

omit [DecidableEq I] in
theorem mass_derivative (t : ℝ) :
    HasDerivAt (mass z V) (-(moment z V V t)) t := by
  have q := moment_derivative c e hz (P:=fun _ => 1) continuous_const
    (D:=1) (by simp) t
  change HasDerivAt (mass z V) _ _ at q
  simpa [moment,evaluated,← integral_neg] using q

end KSVacuum.Perturbed
