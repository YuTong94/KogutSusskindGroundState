import KSVacuum.OutcomeLaw

/-!
# An explicit majority bound for independent attempts

On each correct sample multiply by 5/6 and on each error multiply by
6/5. The product is at least one if no strict majority is correct.
This yields a geometric bound even for a .58 per-sample guarantee.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement

variable {α : Type*} [Fintype α] {n : ℕ} {P : α → Prop}

def majority (P : α → Prop) (w : Fin n → α) := n < 2 * #{i | P (w i)}
def score (P : α → Prop) (a : α) : ℝ := if P a then 5/6 else 6/5

omit [Fintype α] in
theorem score_pos (P : α → Prop) (a : α) : 0 < score P a := by
  unfold score
  split <;> norm_num

theorem score_mean (p : Law α) (P : α → Prop) :
    p.mean (score P) = 6/5 - 11/30*p.prob P := by
  have e : ∀ a, p.weight a * score P a =
      p.weight a * (6/5) - 11/30 * (if P a then p.weight a else 0) := by
    intro a
    unfold score
    split <;> ring
  rw [p.prob_sum,Law.mean]
  simp_rw [e]
  rw [sum_sub_distrib,← sum_mul,← mul_sum,p.total,one_mul]

omit [Fintype α] in
theorem score_product (w : Fin n → α) (h : ¬majority P w) :
    1 ≤ ∏ i, score P (w i) := by
  have e := card_filter_add_card_filter_not (s := univ) (fun i => P (w i))
  rw [card_univ,Fintype.card_fin] at e
  unfold majority at h
  simp only [score,prod_ite,prod_const]
  rw [show (5/6:ℝ) = (6/5)⁻¹ by norm_num,inv_pow,← div_eq_inv_mul]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega))

theorem majority_tail (p : Law α) (h : 29/50 ≤ p.prob P) (n : ℕ) :
    (p.iid n).prob (fun w => ¬majority P w) ≤ (99/100:ℝ)^n := by
  apply le_trans (b := (p.iid n).mean (fun w => ∏ i, score P (w i)))
  · apply Law.mean_mono
    intro w
    split
    · exact score_product _ ‹_›
    · exact prod_nonneg fun _ _ => (score_pos _ _).le
  rw [p.iid_mean]
  have e := p.prob_le_one P
  apply pow_le_pow_left₀
  · rw [score_mean]; linarith
  · rw [score_mean]; linarith

def rounds (p : ℕ) := 100*(p+7)+1

theorem tail_budget {p : ℕ} {ε : ℝ} (he : (1/2:ℝ)^p ≤ ε) :
    (99/100:ℝ)^rounds p ≤ ε/100 := by
  have h : (99/100:ℝ)^100 ≤ 1/2 := by norm_num
  have a : 0 ≤ ε := le_trans (by positivity) he
  rw [rounds,pow_succ,pow_mul]
  apply (mul_le_of_le_one_right (by positivity) (by norm_num : (99/100:ℝ) ≤ 1)).trans
  apply (pow_le_pow_left₀ (by positivity) h (p+7)).trans
  rw [pow_add]
  linarith

theorem majority_bits (q : Law α) (h : 29/50 ≤ q.prob P) {p : ℕ} {ε : ℝ}
    (he : (1/2:ℝ)^p ≤ ε) :
    1-ε/100 ≤ (q.iid (rounds p)).prob (majority P) := by
  have t := (majority_tail q h (rounds p)).trans (tail_budget he)
  rw [Law.complement] at t
  linarith

end KSVacuum.Measurement
