import KSVacuum.MicroHeatBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Vanishing relative error of the paired nonzero images near the identity
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

/-- The exact single-link Haar prefactor is twice the lower Gaussian bound constant. -/
theorem haar_gaussian {t : ℝ} (ht : 0 < t) :
    2 * heatScale t = 16*π^2 / ((2*π*t) ^ ((3:ℝ)/2)) := by
  apply mul_left_cancel₀ (exp_pos (t/8)).ne'
  rw [← mul_assoc,mul_comm (exp (t/8)) 2,← amplitude_scale ht,amplitude_formula ht]
  ring

variable {t θ : ℝ} (ht : 0 < t) (hu : t ≤ 1)
include ht

theorem reciprocal_decay : exp (-1/t) ≤ t := by
  have d : 1/t ≤ exp (1/t) := by linarith only [add_one_le_exp (1/t)]
  rw [neg_div,exp_neg]
  exact (inv_anti₀ (by positivity) d).trans_eq (by simp)

include hu

theorem pair_small (e : 0 < θ) (h : θ ≤ π/2) (n : ℕ) :
    0 ≤ nearPair t θ n ∧ nearPair t θ n ≤ (8*t*oddGaussian t θ) * (1/2:ℝ)^n := by
  refine ⟨(near_pair ht hu e h n).1,?_⟩
  have a := near_left h n
  have b := pow_le_pow_left₀ (by positivity) a 2
  have m : 2*θ^2 + 1 + n ≤ (2*π*(n+1:ℝ)-θ)^2 := by
    have r : θ ≤ 2 := by linarith [pi_lt_four]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have w := winding_decay ht hu n m
  rw [show -(2*θ^2+1)/t = -2*θ^2/t + -1/t by ring,exp_add] at w
  have u := w.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (reciprocal_decay ht) (exp_pos _).le) (by positivity))
  have k := odd_gap ht hu (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    1 ≤ 2*π*(n+1:ℝ)-θ) (by linarith : 2*π*(n+1:ℝ)-θ < 2*π*(n+1:ℝ)+θ)
  rw [near_pair_eq]
  refine k.2.trans ?_
  rw [show 2*π*(n+1:ℝ)+θ-(2*π*(n+1:ℝ)-θ) = 2*θ by ring,oddGaussian]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : 0 ≤ 2*θ)).trans_eq (by ring)

theorem image_small (e : 0 < θ) (h : θ ≤ π/2) :
    (1-16*t) * oddGaussian t θ ≤ ∑' n, imageTerm t θ n := by
  have g := geometric_control (pair_small ht hu e h)
  have y := image_hasSum ht θ
  have z : (∑' n, imageTerm t θ n) = oddGaussian t θ - ∑' n, nearPair t θ n := by
    rw [y.tsum_eq,int_pair y]
    unfold nearPair
    rw [tsum_neg,sub_neg_eq_add]
    simp [imageTerm]
  rw [z]
  linarith only [g.2]

end KSVacuum.Physical.PW.Micro
