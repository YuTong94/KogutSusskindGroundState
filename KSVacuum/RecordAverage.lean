import KSVacuum.OutcomeLaw

/-!
# Averaging flagged probabilities over measurement records

If an exceptional event has probability at most η, it can change
the unconditional probability of an outcome by at most η.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement.Law

variable {α : Type*} [Fintype α] (p : Law α) {a b η : ℝ} {f g : α → ℝ}

theorem mean_sub (f g : α → ℝ) :
    p.mean (fun i => f i - g i) = p.mean f - p.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem scale (a : ℝ) (f : α → ℝ) :
    p.mean (fun i => a * f i) = a * p.mean f := by
  simp only [mean,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mean_le (h : ∀ i, f i ≤ b) : p.mean f ≤ b :=
  (p.mean_mono (g := fun _ => b) h).trans_eq (p.mean_const _)

theorem le_mean (h : ∀ i, a ≤ f i) : a ≤ p.mean f :=
  (p.mean_const a).symm.trans_le (p.mean_mono h)

theorem abs_mean_le (f : α → ℝ) : |p.mean f| ≤ p.mean (fun i => |f i|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (p.nonneg i)]

theorem mean_diff (h : ∀ i, |f i - g i| ≤ b) : |p.mean f - p.mean g| ≤ b := by
  rw [← mean_sub]
  exact (p.abs_mean_le _).trans (p.mean_le h)

theorem high_mean {P : α → Prop} (h : 1-η ≤ p.prob P) (ha : 0 ≤ a)
    (hf : ∀ i, 0 ≤ f i) (hk : ∀ i, P i → a ≤ f i) : (1-η)*a ≤ p.mean f := by
  apply (mul_le_mul_of_nonneg_right h ha).trans
  rw [prob,mul_comm,← scale]
  apply p.mean_mono
  intro i
  split
  · rw [mul_one]; exact hk i ‹_›
  · rw [mul_zero]; exact hf _

theorem errors {P : α → Prop} (h : 1-η ≤ p.prob P) (hb : 0 ≤ b)
    (hf : ∀ i, |f i - g i| ≤ 1) (hk : ∀ i, P i → |f i-g i| ≤ b) :
    |p.mean f - p.mean g| ≤ b+η := by
  rw [← mean_sub]
  apply (p.abs_mean_le _).trans
  have e : p.prob (fun i => ¬P i) ≤ η := by rw [complement]; linarith
  apply le_trans _ (add_le_add (p.mean_const b).le e)
  rw [prob,← mean_add]
  apply p.mean_mono
  intro i
  by_cases k : P i
  · simpa [k] using hk i k
  · simpa [k] using (hf i).trans (le_add_of_nonneg_left hb)

end KSVacuum.Measurement.Law
