import KSVacuum.RestrictedAction

/-!
# Product Haar mass at the first stopping scale in §4
-/

noncomputable section
open MeasureTheory Real Set
namespace KSVacuum.Haar

variable {ι : Type} [Fintype ι] {E ρ B : ℝ}

def boxLoss (ρ : ℝ) (d : ℕ) := -(d:ℝ) * log ((ρ^2 / 4)^4)

theorem cap_product (hp : 0 < ρ) (hs : ρ ≤ 1) (h : boxLoss ρ (Fintype.card ι) ≤ B) :
    exp (-B) ≤ (product probability ι).real (box ι ρ) := by
  rw [box_mass]
  apply le_trans _ (pow_le_pow_left₀ (by positivity)
    (cap_mass (r := ρ^2) (by positivity) (pow_le_one₀ hp.le hs)) _)
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
  unfold boxLoss at h
  linarith

namespace RestrictedAction
variable (a : RestrictedAction ι ρ E)

theorem lower (hp : 0 < ρ) (hs : ρ ≤ 1) (h : boxLoss ρ (Fintype.card ι) ≤ B) :
    exp (-B) * exp (-E) ≤ ∫ y, a.density y ∂product probability ι := by
  apply (mul_le_mul_of_nonneg_right (cap_product hp hs h) (exp_pos _).le).trans
  rw [← smul_eq_mul,← integral_indicator_const _ (measurable_box ι ρ)]
  refine integral_mono ((integrable_const _).indicator (measurable_box ι ρ)) a.int ?_
  intro y
  by_cases e : y ∈ box ι ρ
  · rw [indicator_of_mem e]
    exact a.local_lower e
  rw [indicator_of_notMem e]
  exact (a.bounds y).1

theorem upper : (∫ y, a.density y ∂product probability ι) ≤ exp E := by
  simpa using integral_mono a.int (integrable_const (exp E)) (fun y => (a.bounds y).2)

theorem estimate (C : ℝ) (hp : 0 < ρ) (hs : ρ ≤ 1) (h : boxLoss ρ (Fintype.card ι) ≤ B) :
    (a.law C).real univ ∈ Icc (exp (C-E-B)) (exp (C+E)) := by
  rw [a.total,show C-E-B = C+(-B + -E) by ring,exp_add,exp_add,exp_add]
  exact ⟨mul_le_mul_of_nonneg_left (a.lower hp hs h) (exp_pos _).le,
    mul_le_mul_of_nonneg_left a.upper (exp_pos _).le⟩

end RestrictedAction
end KSVacuum.Haar
