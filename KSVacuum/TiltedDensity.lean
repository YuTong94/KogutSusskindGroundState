import KSVacuum.RealGaussianVolume

/-!
# Finite Gaussian integrals with a bounded coordinatewise Lipschitz tilt

The lower bound on the potential may depend on the number of variables.
Only the one-coordinate variation enters the relative estimates.
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}

def weight (z : ℝ) (V : (I → ℝ) → ℝ) (x : I → ℝ) :=
  exp (-(∑ i, x i ^ 2)/(2*z) - V x)

structure Potential (L : ℝ) (V : (I → ℝ) → ℝ) : Prop where
  pos : 0 ≤ L
  cont : Continuous V
  lower : ∃ B : ℝ, ∀ x, B ≤ V x
  change : ∀ (x : I → ℝ) i (t : ℝ), V (x + Pi.single i t) - V x ≤ L*|t|

omit [DecidableEq I] in
theorem weight_pos (z : ℝ) (V : (I → ℝ) → ℝ) (x : I → ℝ) :
    0 < weight z V x := exp_pos _

namespace Potential
variable (h : Potential L V)
include h

theorem continuous (z : ℝ) : Continuous (weight z V) := by
  have := h.cont
  unfold weight
  fun_prop

theorem integrable (hz : 0 < z) : Integrable (weight z V) := by
  obtain ⟨B,b⟩ := h.lower
  have g : Integrable (fun x : I → ℝ => exp (-(∑ i, x i ^ 2)/(2*z))) := by
    have p := Integrable.fintype_prod (μ:=fun _ : I => (volume : Measure ℝ))
      (f:=fun _ t => exp (-(1/(2*z)) * t^2))
      (fun _ => integrable_exp_neg_mul_sq (by positivity))
    have e (x : I → ℝ) : -(∑ i, x i ^ 2)/(2*z) = ∑ i, -(1/(2*z))*x i ^ 2 := by
      rw [← mul_sum]; ring
    simp_rw [e,exp_sum]
    exact p
  apply (g.mul_const (exp (-B))).mono' (h.continuous z).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (weight_pos ..),weight,← exp_add,exp_le_exp]
  linarith [b x]

theorem positive (hz : 0 < z) : 0 < ∫ x, weight z V x :=
  integral_pos_of_integrable_nonneg_ne_zero (x:=0) (h.continuous z)
    (h.integrable hz) (fun _ => (exp_pos _).le) (exp_pos _).ne'

end Potential
end KSVacuum.Perturbed
