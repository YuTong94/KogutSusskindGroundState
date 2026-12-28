import KSVacuum.SelectionWindow

/-!
# Exponential median deviation and copy counts for the common endpoint
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open Fourier

set_option maxRecDepth 8000

variable {α : Type*} [Fintype α] {n : ℕ} {P : α → Prop}

def factor (P : α → Prop) (a : α) : ℝ := if P a then 1/4 else 4

omit [Fintype α] in
theorem factor_pos (P : α → Prop) (a : α) : 0 < factor P a := by
  unfold factor
  split <;> norm_num

theorem factor_mean (p : Law α) (P : α → Prop) :
    p.mean (factor P) = 4 - 15/4*p.prob P := by
  have e : ∀ a, p.weight a * factor P a =
      p.weight a * (4) - 15/4 * (if P a then p.weight a else 0) := by
    intro a
    unfold factor
    split <;> ring
  rw [p.prob_sum,Law.mean]
  simp_rw [e]
  rw [sum_sub_distrib,← sum_mul,← mul_sum,p.total,one_mul]

omit [Fintype α] in
theorem factor_product (w : Fin n → α) (h : ¬majority P w) :
    1 ≤ ∏ i, factor P (w i) := by
  have e := card_filter_add_card_filter_not (s := univ) (fun i => P (w i))
  rw [card_univ,Fintype.card_fin] at e
  unfold majority at h
  simp only [factor,prod_ite,prod_const]
  rw [show (1/4:ℝ) = (4)⁻¹ by norm_num,inv_pow,← div_eq_inv_mul]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega))

theorem accurate_majority (p : Law α) (h : 49/50 ≤ p.prob P) (n : ℕ) :
    (p.iid n).prob (fun w => ¬majority P w) ≤ (1/2:ℝ)^n := by
  apply le_trans (b := (p.iid n).mean (fun w => ∏ i, factor P (w i)))
  · apply Law.mean_mono
    intro w
    split
    · exact factor_product _ ‹_›
    · exact prod_nonneg fun _ _ => (factor_pos _ _).le
  rw [p.iid_mean]
  have e := p.prob_le_one P
  apply pow_le_pow_left₀
  · rw [factor_mean]; linarith
  · rw [factor_mean]; linarith


def copies (p : ℕ) := 4*p+20
def thresholdBits (A p : ℕ) := 2*p+Nat.clog 2 A+12
def count (A p : ℕ) := 2 * (thresholdBits A p / 2) + 1

theorem counts (A p : ℕ) : thresholdBits A p ≤ count A p ∧
    count A p ≤ thresholdBits A p+1 ∧ Odd (count A p) :=
  ⟨by unfold count; omega,by unfold count; omega,⟨_,rfl⟩⟩

theorem count_pos (A p : ℕ) : 0 < count A p := by unfold count; omega

theorem count_min {A p j : ℕ} (h : thresholdBits A p ≤ j) (hj : Odd j) : count A p ≤ j := by
  obtain ⟨k,hk⟩ := hj
  unfold count
  omega

def accuracy (p : ℕ) := (1/2:ℝ)^p

theorem accuracy_pos (p : ℕ) : 0 < accuracy p := by unfold accuracy; positivity

theorem count_budget (A p : ℕ) :
    A * (1/2:ℝ)^count A p ≤ accuracy p^2/4096 := by
  have k : (A:ℝ) ≤ 2^Nat.clog 2 A := by exact_mod_cast Nat.le_pow_clog (by decide) A
  apply (mul_le_mul k (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (counts A p).1) (by positivity) (by positivity)).trans_eq
  rw [thresholdBits,pow_add,pow_add,mul_comm 2 p,pow_mul,accuracy]
  rw [show (1/2:ℝ)^Nat.clog 2 A = (2^Nat.clog 2 A : ℝ)⁻¹ by rw [one_div,inv_pow]]
  field_simp
  ring

theorem overall_budget (A p : ℕ) :
    (1/2:ℝ)^copies p + A * (1/2:ℝ)^count A p ≤ accuracy p^2/100 := by
  have k : (1/2:ℝ)^copies p ≤ (1/2:ℝ)^(p*2+12) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold copies; omega)
  rw [pow_add,pow_mul] at k
  apply (add_le_add k (count_budget A p)).trans
  unfold accuracy
  linarith only [sq_nonneg ((1/2:ℝ)^p)]

end KSVacuum.Measurement.Selection
