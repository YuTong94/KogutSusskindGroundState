import KSVacuum.PWArithmetic

/-!
# Common integer denominator for every moment of bounded degree
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature.Hopf

theorem factors_dvd {n N : ℕ} (h : n ≤ N) : factors 4 n ∣ factors 4 N := by
  induction N, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ N _ ih => rw [factors_succ]; exact dvd_mul_of_dvd_left ih _

theorem denom {r s t u N : ℕ} (h : r+s+t+u ≤ N) :
    (evaluate r s t u).2 ∣ factors 4 N := by
  unfold evaluate
  split_ifs
  · exact factors_dvd (by omega : r/2+s/2+t/2+u/2 ≤ N)
  · exact one_dvd _

theorem denom_size (n : ℕ) : factors 4 n ≤ 2^momentBits n := by
  apply (factors_le (by decide) (le_refl n)).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)

def Term.parts (t : Term) := evaluate t.first t.second t.third t.fourth

def Term.numerator (n : ℕ) (t : Term) :=
  t.coeff * t.parts.1 * (factors 4 n / t.parts.2)

theorem Term.divides {t : Term} {n : ℕ} (h : t.degree ≤ n) :
    t.parts.2 ∣ factors 4 n := denom h

theorem Term.numerator_eq {t : Term} {n : ℕ} (h : t.degree ≤ n) :
    (t.numerator n:ℚ) = factors 4 n *
      ((t.coeff:ℚ) * rationalMoment t.first t.second t.third t.fourth) := by
  have hp : (t.parts.2:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (evaluate_bits h).1.ne'
  have e : (↑(factors 4 n / t.parts.2):ℚ) * t.parts.2 = factors 4 n := by
    exact_mod_cast Nat.div_mul_cancel (Term.divides h)
  change (↑(t.coeff*t.parts.1*(factors 4 n/t.parts.2)):ℚ) =
    factors 4 n * (t.coeff * ((t.parts.1:ℚ)/t.parts.2))
  push_cast
  field_simp
  linear_combination (t.coeff:ℚ) * t.parts.1 * e

def budget (n : ℕ) := n + 2*momentBits n

theorem Term.numerator_bound {t : Term} {n : ℕ} (h : t.Small n) :
    t.numerator n ≤ 2^budget n := by
  have e : t.parts.1 ≤ 2^momentBits n := (evaluate_bits h.2.1).2.1.le
  have u : factors 4 n / t.parts.2 ≤ 2^momentBits n :=
    (Nat.div_le_self _ _).trans (denom_size n)
  rw [budget,two_mul,← add_assoc,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul h.1 e) u

end KSVacuum.Physical.PW
