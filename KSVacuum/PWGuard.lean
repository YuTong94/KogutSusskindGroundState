import KSVacuum.PWCost

/-!
# A linear guard-bit allowance for evaluation of a normalized basis function
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature.Hopf
variable {n : ℕ}

theorem normalization_bound (r s : At n) : normalize r s ≤ (2:ℝ)^(n+1) := by
  have h : (1:ℝ) ≤ n.choose r.val := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ r.isLt)
  have h₁ : (n:ℝ)+1 ≤ 2^(n+1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n+1)).le
  have h₂ : (n.choose s.val:ℝ) ≤ 2^(n+1) := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  apply (Real.sqrt_le_iff).mpr
  rw [sq]
  exact ⟨by positivity,(div_le_self (by positivity) h).trans
    (mul_le_mul h₁ h₂ (by positivity) (by positivity))⟩

def coefficient (r s : At n) (p : Slots r) :=
  (normalize r s:ℂ) * ((raw r s p).coeff:ℂ) * Complex.I^(raw r s p).rot

def monomial (t : Term) (q : GroupQ) : ℂ :=
  ((a q^t.first * b q^t.second * c q^t.third * d q^t.fourth : ℝ) : ℂ)

theorem polynomial (r s : At n) (q : GroupQ) :
    psi r s q = ∑ p : Slots r, coefficient r s p * monomial (raw r s p) q := by
  rw [psi_expansion,mul_sum]
  exact sum_congr rfl fun p _ => by simp only [Term.val,coefficient,monomial,mul_assoc]

theorem coefficient_bound (r s : At n) (p : Slots r) :
    ‖coefficient r s p‖ ≤ 2^(15*(n+1)) := by
  have h : ((raw r s p).coeff:ℝ) ≤ (2:ℝ)^(14*n) := by exact_mod_cast (raw_small r s p).1
  rw [coefficient,norm_mul,norm_mul,norm_pow,Complex.norm_I,one_pow,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ normalize r s from Real.sqrt_nonneg _),Complex.norm_natCast]
  apply (mul_le_mul (normalization_bound r s) h (by positivity) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem mass (r s : At n) :
    ∑ p : Slots r, ‖coefficient r s p‖ ≤ 2^(20*(n+1)) := by
  have h : (Fintype.card (Slots r):ℝ) ≤ ((2:ℝ)^(n+1))^5 := by
    exact_mod_cast (raw_size r).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  apply (sum_le_sum (s := univ) (fun p _ => coefficient_bound r s p)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
  rw [← pow_mul,← pow_add,show (n+1)*5+15*(n+1) = 20*(n+1) by ring]

theorem guard (r s : At n) (q : GroupQ) (b : ℕ) (y : Slots r → ℂ)
    (h : ∀ i, ‖y i - monomial (raw r s i) q‖ ≤ ((2:ℝ)^(b+20*(n+1)))⁻¹) :
    ‖(∑ i, coefficient r s i * y i) - psi r s q‖ ≤ ((2:ℝ)^b)⁻¹ := by
  rw [polynomial,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ‖coefficient r s i‖ * ((2:ℝ)^(b+20*(n+1)))⁻¹ := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul,pow_add]
      apply (mul_le_mul_of_nonneg_right (mass r s) (by positivity)).trans_eq
      field_simp

end KSVacuum.Physical.PW
