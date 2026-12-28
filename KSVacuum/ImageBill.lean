import KSVacuum.LogThreshold

/-!
# Summable trace errors for a sequence of time periods

We number the steps from the coarsest back toward the microscopic scale.
Incrementing the period by one is enough for the estimate.
-/

noncomputable section
open Finset Real
namespace KSVacuum.CircleLog
open Weak

variable {x A d : ℝ} {i n : ℕ}

def charge (d : ℝ) := 6 / (d/2)^3

theorem cubic (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) :
    t^3 * exp (-d*t) ≤ charge d * exp (-(d/2)*t) := by
  have e := pow_div_factorial_le_exp ((d/2)*t) (by positivity) 3
  rw [mul_pow] at e
  norm_num [Nat.factorial] at e
  have v : t^3 ≤ charge d * exp (d/2*t) := by
    rw [charge,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  apply (mul_le_mul_of_nonneg_right v (exp_pos _).le).trans_eq
  rw [mul_assoc,← exp_add]
  ring_nf

theorem log_cube (hx : 0 < x) : exp (-(3:ℝ)*R x) = x^3 := by
  rw [R,one_div,log_inv,neg_mul_neg,show (3:ℝ) = (3:ℕ) by norm_num,
    exp_natCast_mul,exp_log hx]

theorem period_cut (hd : 0 < d) (hx : 0 < x) (hR : 6/d ≤ R x)
    {t : ℝ} (ht : R x ^ 2 + i ≤ t) :
    exp (-(d/2)*t) ≤ x^3 * exp (-(d/2))^i := by
  have h : 0 < R x := (by positivity : 0 < 6/d).trans_le hR
  have p := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hR) h.le
  rw [← log_cube hx,← exp_natCast_mul,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left ht hd.le]

theorem sparse (hd : 0 < d) (hx : 0 < x) (hR : 6/d ≤ R x)
    {t v : ℝ} (ht : R x ^ 2 + i ≤ t) (hA : 0 ≤ A) (hv : v*x^2 ≤ A*t^3) :
    v * exp (-d*t) ≤ A * charge d * x * exp (-(d/2))^i := by
  have ht₀ : 0 ≤ t := le_trans (by positivity) ht
  have hp : 0 < charge d := by unfold charge; positivity
  apply (mul_le_mul_iff_left₀ (show 0 < x^2 by positivity)).mp
  calc
    _ = v*x^2 * exp (-d*t) := by ring
    _ ≤ A*t^3 * exp (-d*t) := by gcongr
    _ ≤ A * (charge d * exp (-(d/2)*t)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (cubic hd t ht₀) hA
    _ ≤ A * (charge d * (x^3 * exp (-(d/2))^i)) := by gcongr; exact period_cut hd hx hR ht
    _ = _ := by ring

end KSVacuum.CircleLog
