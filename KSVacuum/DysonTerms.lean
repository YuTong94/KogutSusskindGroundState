import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Iterated integrals for a time-dependent evolution

The time-ordered terms take values in an arbitrary complete normed
algebra. The factorial bound holds on both sides of zero by a linear
change of variables in the oriented interval integral.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KSVacuum.Dyson

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  {G : ℝ → B} {M : ℝ}

def term (G : ℝ → B) : ℕ → ℝ → B
  | 0 => fun _ => 1
  | n+1 => fun t => ∫ s in (0:ℝ)..t, G s * term G n s

theorem integral_deriv {f : ℝ → B} (h : Continuous f) (t : ℝ) :
    HasDerivAt (fun z => ∫ s in (0:ℝ)..z, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem term_continuous (hg : Continuous G) (n : ℕ) : Continuous (term G n) := by
  induction n with
  | zero => rw [term]; exact continuous_const
  | succ n ih =>
    rw [term,continuous_iff_continuousAt]
    exact fun t => (integral_deriv (hg.mul ih) t).continuousAt

theorem term_deriv (hg : Continuous G) (n : ℕ) (t : ℝ) :
    HasDerivAt (term G (n+1)) (G t * term G n t) t := by
  rw [term]
  exact integral_deriv (hg.mul (term_continuous hg n)) t

omit [CompleteSpace B] in
theorem term_initial (G : ℝ → B) (n : ℕ) : term G (n+1) 0 = 0 := by
  simp only [term,intervalIntegral.integral_same]

omit [CompleteSpace B] in
theorem monomial_bound {f : ℝ → B} {t c : ℝ} {n : ℕ}
    (h : ∀ u ∈ Ioc (0:ℝ) 1, ‖f (t*u)‖ ≤ c * u^n) :
    ‖∫ s in (0:ℝ)..t, f s‖ ≤ |t| * (c / (n+1:ℝ)) := by
  have e := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f t
  rw [mul_zero,mul_one] at e
  rw [← e,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall h) (by exact (continuous_const.mul
      (continuous_id'.pow n)).intervalIntegrable _ _)).trans_eq
  rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _)]
  ring

omit [CompleteSpace B] in
theorem term_bound (ho : ‖(1:B)‖ ≤ 1) (hg : ∀ y, ‖G y‖ ≤ M) (n : ℕ) (t : ℝ) :
    ‖term G n t‖ ≤ (M*|t|)^n / n.factorial := by
  have hm : 0 ≤ M := (norm_nonneg _).trans (hg 0)
  induction n generalizing t with
  | zero => simpa only [term,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] using ho
  | succ n ih =>
    rw [term]
    apply le_trans (b := |t| * ((M * ((M*|t|)^n/n.factorial))/(n+1:ℝ)))
    · apply monomial_bound
      intro u hu
      apply (norm_mul_le _ _).trans
      apply (mul_le_mul (hg _) (ih (t*u)) (norm_nonneg _) hm).trans_eq
      rw [abs_mul,abs_of_nonneg hu.1.le,← mul_assoc,mul_pow]
      ring
    · rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      exact le_of_eq (by rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]; ring)

end KSVacuum.Dyson
