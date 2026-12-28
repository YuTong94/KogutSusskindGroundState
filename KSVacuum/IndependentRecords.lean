import KSVacuum.FilterProtocol

/-!
# Candidate records and their independent product

Record types are common to the candidates. Their laws need not
agree. The selection argument needs only their marginals.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement.Law

variable {α κ : Type} [Fintype α] [Fintype κ] (p : κ → Law α)

def joint : Law (κ → α) where
  weight w := ∏ i, (p i).weight (w i)
  nonneg w := prod_nonneg fun _ _ => Law.nonneg _ _
  total := by
    rw [← Fintype.prod_sum (fun i a => (p i).weight a)]
    simp [Law.total]

theorem marginal (i : κ) (f : α → ℝ) :
    (joint p).mean (fun w => f (w i)) = (p i).mean f := by
  let g (j : κ) (a : α) := (p j).weight a * (if i = j then f a else 1)
  calc
    _ = ∑ w : κ → α, ∏ j, g j (w j) := by
      rw [mean]
      refine sum_congr rfl fun w _ => ?_
      rw [show ∏ j, g j (w j) = (∏ j, (p j).weight (w j)) *
        (∏ j, if i = j then f (w j) else 1) from prod_mul_distrib]
      simp [joint]
    _ = _ := by
      rw [← Fintype.prod_sum g,prod_eq_single_of_mem i (mem_univ _) (fun j _ h => ?_)]
      · simp [g,mean]
      · simp [g,h.symm,Law.total]

variable (l : Law α)

def given (P : α → Prop) (h : 0 < l.prob P) : Law α where
  weight a := (if P a then l.weight a else 0) / l.prob P
  nonneg a := div_nonneg (by split; exact l.nonneg _; rfl) h.le
  total := by rw [← sum_div,← prob_sum,div_self h.ne']

theorem given_mean (P : α → Prop) (h : 0 < l.prob P) (f : α → ℝ) :
    l.prob P * (l.given P h).mean f = l.mean (fun a => if P a then f a else 0) := by
  rw [mean,mul_sum,mean]
  refine sum_congr rfl fun a _ => ?_
  rw [given]
  dsimp only
  rw [← mul_assoc,mul_div_cancel₀ _ h.ne']
  split <;> simp

end KSVacuum.Measurement.Law
