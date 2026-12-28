import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Finite measurement records and independent repetitions

Probabilities are real weights, which can be zero. Retaining such
records simplifies comparisons of experiments on the same registers.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement

structure Law (α : Type*) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  total : ∑ a, weight a = 1

namespace Law
variable {α β : Type*} [Fintype α] [Fintype β] (p : Law α)

def mean (f : α → ℝ) := ∑ a, p.weight a * f a

def prob (P : α → Prop) := p.mean (fun a => if P a then 1 else 0)

theorem prob_sum (P : α → Prop) : p.prob P = ∑ a, if P a then p.weight a else 0 := by
  simp [prob,mean,mul_ite]

theorem mean_const (c : ℝ) : p.mean (fun _ => c) = c := by
  rw [mean,← sum_mul,p.total,one_mul]

theorem mean_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : p.mean f ≤ p.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

theorem mean_sum {f : α → β → ℝ} :
    p.mean (fun a => ∑ b, f a b) = ∑ b, p.mean (fun a => f a b) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem mean_add (f g : α → ℝ) :
    p.mean (fun a => f a + g a) = p.mean f + p.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem prob_nonneg (P : α → Prop) : 0 ≤ p.prob P := by
  rw [prob_sum]
  exact sum_nonneg fun i _ => by split <;> first | exact p.nonneg _ | exact le_rfl

theorem prob_le_one (P : α → Prop) : p.prob P ≤ 1 := by
  rw [prob_sum,← p.total]
  exact sum_le_sum fun i _ => by split <;> first | exact p.nonneg _ | exact le_rfl

theorem prob_mono {P Q : α → Prop} (h : ∀ a, P a → Q a) : p.prob P ≤ p.prob Q := by
  apply p.mean_mono
  intro a
  by_cases t : P a
  · simp [t,h a t]
  simp [t]
  split <;> norm_num

theorem complement (P : α → Prop) : p.prob (fun a => ¬P a) = 1 - p.prob P := by
  rw [eq_sub_iff_add_eq,prob,prob,← mean_add]
  apply Eq.trans _ (p.mean_const 1)
  congr 1
  funext a
  by_cases t : P a <;> simp [t]

theorem union (P Q : α → Prop) : p.prob (fun a => P a ∨ Q a) ≤ p.prob P + p.prob Q := by
  rw [prob,prob,prob,← mean_add]
  apply p.mean_mono
  intro a
  by_cases a₁ : P a <;> by_cases a₂ : Q a <;> norm_num [a₁,a₂]

theorem union_many (P : β → α → Prop) :
    p.prob (fun a => ∃ b, P b a) ≤ ∑ b, p.prob (P b) := by
  simp only [prob]
  rw [← mean_sum (f := fun a b => if P b a then 1 else 0)]
  apply p.mean_mono
  intro a
  have h (b : β) (_ : b ∈ univ) : (0:ℝ) ≤ if P b a then 1 else 0 := by split <;> norm_num
  split
  · rename_i e
    obtain ⟨b,hb⟩ := e
    simpa only [ite_eq_left hb] using single_le_sum h (mem_univ b)
  · exact sum_nonneg h

def iid (n : ℕ) : Law (Fin n → α) where
  weight w := ∏ i, p.weight (w i)
  nonneg _ := prod_nonneg fun _ _ => p.nonneg _
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) a => p.weight a)]
    simp [p.total]

theorem iid_mean (n : ℕ) (f : α → ℝ) :
    (p.iid n).mean (fun w => ∏ i, f (w i)) = (p.mean f)^n := by
  rw [mean]
  simp only [iid,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) a => p.weight a * f a)]
  simp [mean]

end Law
end KSVacuum.Measurement
