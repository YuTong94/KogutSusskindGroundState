import KSVacuum.MicroHeatOdd
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Geometric majorants for the two pairings of the winding numbers
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {t x θ H : ℝ} (ht : 0 < t) (hu : t ≤ 1)

theorem winding_half : exp (-1) ≤ (1/2:ℝ) := by
  rw [exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 1])

include ht hu in
theorem winding_decay (n : ℕ) (e : H + n ≤ x^2) :
    exp (-x^2/t) ≤ exp (-H/t) * (1/2:ℝ)^n := by
  have d : -x^2/t ≤ -H/t + (n:ℝ)*(-1) := by
    rw [div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine (exp_le_exp.mpr d).trans ?_
  rw [exp_add,exp_natCast_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le winding_half n) (exp_pos _).le

theorem near_left (h : θ ≤ π/2) (n : ℕ) :
    4 + (n:ℝ) ≤ 2*π*(n+1:ℝ) - θ := by
  nlinarith [pi_gt_three,Nat.cast_nonneg (α := ℝ) n]

include ht hu in
theorem near_decay (e : 0 < θ) (h : θ ≤ π/2) (n : ℕ) :
    exp (-(2*π*(n+1:ℝ)-θ)^2/t) ≤ exp (-2*θ^2/t) * (1/2:ℝ)^n / 256 := by
  have a := near_left h n
  have u : θ ≤ 2 := by linarith [pi_lt_four]
  have b := pow_le_pow_left₀ (by positivity) a 2
  have z : 2*θ^2 + ((n+8:ℕ):ℝ) ≤ (2*π*(n+1:ℝ)-θ)^2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply (winding_decay ht hu (n+8) z).trans_eq
  rw [pow_add,neg_mul]
  ring

theorem far_left (e : π/2 ≤ θ) (n : ℕ) : 1 ≤ θ+2*π*n := by
  have d : 0 ≤ 2*π*n := by positivity
  linarith [pi_gt_three]

include ht hu in
theorem far_decay (e : π/2 ≤ θ) (n : ℕ) :
    exp (-(θ+2*π*n)^2/t) ≤ exp (-θ^2/t) * (1/2:ℝ)^n := by
  have d : θ+(n:ℝ) ≤ θ+2*π*n := by nlinarith [pi_gt_three,Nat.cast_nonneg (α := ℝ) n]
  have y : 1 ≤ θ := by linarith [pi_gt_three]
  have a := pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) d 2
  apply winding_decay ht hu
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end KSVacuum.Physical.PW.Micro
