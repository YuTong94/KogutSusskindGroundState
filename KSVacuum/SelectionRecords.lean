import KSVacuum.IndependentRecords

/-!
# Joint laws with visible records and hidden spectral labels
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]

def attach (p : Law α) (q : α → Law β) : Law (α × β) where
  weight x := p.weight x.1 * (q x.1).weight x.2
  nonneg x := mul_nonneg (p.nonneg _) ((q _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Law.total,mul_one]

theorem average_joint (p : κ → Law α) (q : κ → α → Law β) (f : (κ → α) → (κ → β) → ℝ) :
    (Law.joint fun i => attach (p i) (q i)).mean
      (fun x => f (fun i => (x i).1) (fun i => (x i).2)) =
    (Law.joint p).mean fun y => (Law.joint fun i => q i (y i)).mean (f y) := by
  let e := Equiv.arrowProdEquivProdArrow κ (fun _ => α) (fun _ => β)
  rw [Law.mean,← e.symm.sum_comp,Fintype.sum_prod_type]
  unfold Law.mean
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change (∏ i, (p i).weight (y i) * (q i (y i)).weight (z i)) * f y z =
    (∏ i, (p i).weight (y i)) * ((∏ i, (q i (y i)).weight (z i)) * f y z)
  rw [prod_mul_distrib,mul_assoc]

def visible (x : κ → α × β) (i : κ) := (x i).1

theorem chosen_probability (p : κ → Law α) (q : κ → α → Law β)
    (pick : (κ → α) → κ) (o : β) :
    (Law.joint fun i => attach (p i) (q i)).prob
      (fun x => (x (pick (visible x))).2 = o) =
    (Law.joint p).mean (fun y => (q (pick y) (y (pick y))).weight o) := by
  let f (y : κ → α) (z : κ → β) : ℝ := if z (pick y) = o then 1 else 0
  refine (average_joint p q f).trans ?_
  congr 1
  funext y
  refine (Law.marginal (fun i => q i (y i)) (pick y)
    (fun b => if b = o then 1 else 0)).trans ?_
  simp [Law.mean]

theorem joint_all (p : κ → Law α) (P : κ → α → Prop) :
    (Law.joint p).prob (fun x => ∀ i, P i (x i)) = ∏ i, (p i).prob (P i) := by
  simp only [Law.prob_sum]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i, P i (x i)
  · rw [ite_eq_left h]
    exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨i,h⟩ := h
  exact (prod_eq_zero (mem_univ i) (ite_eq_right h)).symm

end KSVacuum.Measurement.Selection
