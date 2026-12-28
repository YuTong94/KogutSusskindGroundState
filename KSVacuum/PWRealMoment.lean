import KSVacuum.PWByParts

/-!
# The real-coordinate moment recurrence from the unit sphere constraint
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Quadrature.Hopf

variable {r s t u : ℕ}

theorem moment_zero : moment 0 0 0 0 = 1 := by
  simp [moment,probReal_univ]

theorem moment_sum (n : ℕ) :
    moment (n+2) 0 0 0 + moment n 2 0 0 + moment n 0 2 0 + moment n 0 0 2 =
    moment n 0 0 0 := by
  simp only [moment,pow_zero,mul_one]
  rw [← integral_add (int_compact (by fun_prop)) (int_compact (by fun_prop)),
    ← integral_add (int_compact (by fun_prop)) (int_compact (by fun_prop)),
    ← integral_add (int_compact (by fun_prop)) (int_compact (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with q
  rw [pow_add, ← mul_add, ← mul_add, ← mul_add, sum_sq, mul_one]

theorem real_step (n : ℕ) :
    ((n:ℝ)+4)*moment (n+2) 0 0 0 = (n+1:ℝ)*moment n 0 0 0 := by
  have b := transfer_b n 1 0 0
  have c := transfer_c n 0 1 0
  have d := transfer_d n 0 0 1
  norm_num at b c d
  rw [← moment_sum n]
  linarith only [b,c,d]

def factors (m n : ℕ) := ∏ j ∈ range n, (m+2*j)

theorem factors_zero (m : ℕ) : factors m 0 = 1 := by simp [factors]
theorem factors_succ (m n : ℕ) :
    factors m (n+1) = factors m n * (m+2*n) :=
  prod_range_succ _ _

theorem factors_pos (m n : ℕ) (h : 0 < m) : 0 < factors m n :=
  Finset.prod_pos (fun _ _ => by omega)

theorem real_moment (n : ℕ) :
    moment (2*n) 0 0 0 = (factors 1 n:ℝ) / factors 4 n := by
  induction n with
  | zero => simp only [mul_zero,moment_zero,factors_zero,Nat.cast_one,div_one]
  | succ n ih =>
    have h := real_step (2*n)
    rw [ih] at h
    have k : (0:ℝ) < factors 4 n := by exact_mod_cast factors_pos 4 n (by decide)
    rw [mul_add,mul_one,factors_succ,factors_succ]
    push_cast at h ⊢
    field_simp at h ⊢
    linarith only [h]

end KSVacuum.Physical.PW
