import KSVacuum.LogThreshold

/-!
# Arbitrary powers of the spacing from either of the manuscript period ranges
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Weak

variable {α d x z L : ℝ} {j : ℕ}

theorem rate_core (a : 0 < α) (b : 0 < d) (u : 0 < x) (v : 0 < z)
    (s : (R x)^2 ≤ x/z) (t : (6*(j:ℝ)/(α*d))^2 ≤ x/z) (l : d*(x/z) ≤ L) :
    exp (-(α/2)*L) ≤ z^j := by
  have p : 0 < x/z := div_pos u v
  have g := log_le_sub_one_of_pos (sqrt_pos.2 p)
  rw [log_sqrt p.le] at g
  have y := (le_abs_self (R x)).trans ((sqrt_sq_eq_abs _).symm.trans_le (sqrt_le_sqrt s))
  have w : 6*(j:ℝ)/(α*d) ≤ √(x/z) :=
    (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.trans_le (sqrt_le_sqrt t))
  have e := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos a b)).mp w) (sqrt_nonneg (x/z))
  rw [show √(x/z) * (α*d) * √(x/z) = α*d*(x/z) by
    rw [mul_right_comm,← sq,sq_sqrt p.le,mul_comm]] at e
  have f : -log z ≤ 3*√(x/z) := by
    rw [R,one_div,log_inv] at y
    rw [log_div u.ne' v.ne'] at g
    linarith only [g,y]
  rw [← log_le_log_iff (exp_pos _) (pow_pos v _),log_exp,log_pow]
  linarith only [e,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left l a.le]

theorem weak_rate (a : 0 < α) (b : 0 < d) (j : ℕ) :
    small (fun x => ∀ z L, 0 < z → z ≤ x / (R x)^2 → d*(x/z) ≤ L →
      exp (-(α/2)*L) ≤ z^j) := by
  apply (log_large (6*(j:ℝ)/(α*d))).mono
  intro x hx _ h z L hz v l
  have t := (le_max_right _ _).trans h
  have w : 0 < R x := zero_lt_one.trans_le ((le_max_left _ _).trans h)
  have r : (R x)^2 ≤ x/z := (le_div_iff₀ hz).mpr
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp v)
  exact rate_core a b hx hz r ((pow_le_pow_left₀ (by positivity) t 2).trans r) l

theorem fixed_rate (a : 0 < α) (b : 0 < d) (j : ℕ) :
    small (fun z => ∀ L, d/z ≤ L → exp (-(α/2)*L) ≤ z^j) := by
  apply (eventual_decay (show (0:ℝ) < 1 by norm_num) ((6*(j:ℝ)/(α*d))^2) 0 zero_lt_one).mono
  intro z hz _ h L l
  simp only [pow_zero,mul_one,rpow_one] at h
  refine rate_core a b zero_lt_one hz ?_ ((le_div_iff₀ hz).mpr h) ?_
  · simpa [R] using (div_nonneg (show (0:ℝ) ≤ 1 by norm_num) hz.le)
  simpa [div_eq_mul_inv] using l

theorem scalar_rate (v : 0 < z) (e : exp (-(α/2)*L) ≤ z^5) :
    z⁻¹ * exp (-(α/2)*L) ≤ z^4 := by
  apply (mul_le_mul_of_nonneg_left e (inv_nonneg.mpr v.le)).trans_eq
  rw [pow_succ',← mul_assoc,inv_mul_cancel₀ v.ne',one_mul]

end KSVacuum.Hessian.Cover
