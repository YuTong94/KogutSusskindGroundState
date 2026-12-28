import KSVacuum.MehlerLaw

/-!
# Closing a one-dimensional interval with sign ±1
-/

noncomputable section
open MeasureTheory Real Finset Filter
namespace KSVacuum.Oscillator.Mehler
variable {s t c u : ℝ}

def join (t a : ℝ) := exp (-t/2) / (1-a*exp (-t))

theorem join_pos (ht : 0 < t) {a : ℝ} (ha : a^2 = 1) : 0 < join t a := by
  have e : a*exp (-t) < 1 := (mul_le_of_le_one_left (exp_pos _).le
    (show a ≤ 1 by nlinarith)).trans_lt (exp_lt_one_iff.mpr (by linarith))
  exact div_pos (exp_pos _) (by linarith)

theorem join_square (ht : 0 < t) {a : ℝ} (ha : a^2 = 1) :
    join t a ^ 2 = (2*(cosh t-a))⁻¹ := by
  have h : 0 < 1-a*exp (-t) := sub_pos.mpr
    ((mul_le_of_le_one_left (exp_pos _).le (show a ≤ 1 by nlinarith)).trans_lt
      (exp_lt_one_iff.mpr (by linarith)))
  have h' : 0 < cosh t-a := by nlinarith [one_lt_cosh.mpr ht.ne']
  have e : exp (-t/2)^2 = exp (-t) := by rw [sq,← exp_add]; congr 1; ring
  have k : exp (-t)*exp t = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  rw [join,div_pow,e,div_eq_iff (pow_ne_zero _ h.ne'),← div_eq_inv_mul,
    eq_div_iff (by positivity : 2*(cosh t-a) ≠ 0),cosh_eq]
  nlinarith only [k,congrArg (fun z : ℝ => z * exp (-t)^2) ha]

theorem close (hc : 0 < c) (ht : 0 < t) {a : ℝ} (ha : a^2 = 1) :
    (∫ x : ℝ, kernel c t x (a*x)) = join t a := by
  have hw := width_pos hc ht
  have h' : 0 < cosh t-a := by nlinarith [one_lt_cosh.mpr ht.ne']
  have e (x : ℝ) : -cost c t x (a*x) = -(width c t * (2*(cosh t-a))) * x^2 := by
    rw [cost,mul_pow,ha]; ring
  simp only [kernel,e]
  rw [integral_const_mul,integral_gaussian]
  apply (sq_eq_sq₀ (by positivity) (join_pos ht ha).le).mp
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),join_square ht ha]
  field_simp

theorem join_bounds (t : ℝ) :
    exp (-t/2) * (1-exp (-t)) ≤ join t (-1) ∧
      join t 1 = exp (-t/2) * (1-exp (-t))⁻¹ := by
  constructor
  · rw [join,neg_one_mul,sub_neg_eq_add,le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (exp_pos (-t/2)).le (sq_nonneg (exp (-t)))]
  · rw [join,one_mul,div_eq_mul_inv]

end KSVacuum.Oscillator.Mehler
