import KSVacuum.RecordAverage

/-!
# Mixtures of finite sample laws

Failed preparations may return any fixed sample. The estimates below
use only successful preparations of a single specified energy label.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement.Law

variable {α β : Type*} [Fintype α] [Fintype β] (q : Law α)

def mixture (r : α → Law β) : Law β where
  weight b := q.mean (fun a => (r a).weight b)
  nonneg _ := q.le_mean fun a => (r a).nonneg _
  total := by
    rw [← mean_sum (f := fun a b => (r a).weight b)]
    simp only [Law.total,q.mean_const]

theorem mixture_prob (r : α → Law β) (P : β → Prop) :
    (q.mixture r).prob P = q.mean (fun a => (r a).prob P) := by
  simp only [prob_sum]
  rw [mean_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : P b
  · simp only [ite_eq_left h]; rfl
  · simp only [ite_eq_right h,q.mean_const]

theorem atom (i : α) {f : α → ℝ} (h : ∀ i, 0 ≤ f i) :
    q.weight i * f i ≤ q.mean f :=
  single_le_sum (f := fun a => q.weight a*f a)
    (fun a _ => mul_nonneg (q.nonneg a) (h a)) (mem_univ i)

def includeFailures (j : α) {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1) : Law α where
  weight i := s*q.weight i + if i = j then 1-s else 0
  nonneg i := add_nonneg (mul_nonneg h (q.nonneg i))
    (by split <;> first | exact sub_nonneg.mpr k | exact le_rfl)
  total := by rw [sum_add_distrib,← mul_sum,q.total]; simp

theorem including_failures (P : α → Prop) (j : α) {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1) :
    s*q.prob P ≤ (q.includeFailures j h k).prob P := by
  rw [prob_sum,prob_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases e : P i
  · simp only [ite_eq_left e,includeFailures]
    apply le_add_of_nonneg_right
    split <;> first | exact sub_nonneg.mpr k | exact le_rfl
  · simp [e]

end KSVacuum.Measurement.Law
