import KSVacuum.UpperTests
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Haar volume correction in the angular variables

This estimates the product of the squared sinc factors in exponential
coordinates. The constant density at zero is kept separate.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Weak

def volumeTerm (a : ℝ) := -log (sinc (a/2)^2)

theorem sinc_lower {a : ℝ} (ha : 0 ≤ a) : 1 - a^2/24 ≤ sinc (a/2) := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [sinc_of_ne_zero (by positivity),le_div_iff₀ (by positivity)]
  linarith [sin_ge_sub_cube (half_pos h).le]

theorem volume_term {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    0 ≤ volumeTerm a ∧ volumeTerm a ≤ a^2 := by
  have h := sinc_lower ha
  let p := sinc (a/2)
  have h₁ : 1/2 ≤ p := by unfold p; nlinarith
  have h₂ : 0 < p := by linarith
  rw [volumeTerm,log_pow]
  push_cast
  have e := log_le_sub_one_of_pos (inv_pos.mpr h₂)
  rw [log_inv] at e
  have e' : p⁻¹ ≤ 1 + a^2/2 := by
    apply (inv_le_iff_one_le_mul₀ h₂).mpr
    have k := mul_le_mul_of_nonneg_right h₁ (sq_nonneg a)
    change 1-a^2/24 ≤ p at h
    linarith [sq_nonneg a]
  have j := log_le_sub_one_of_pos h₂
  have k : p ≤ 1 := sinc_le_one _
  change 0 ≤ -(2 * log p) ∧ -(2 * log p) ≤ a^2
  constructor <;> linarith

namespace Coordinates
variable {L : ℕ} {hl : 0 < L} {ι : Type*} [Fintype ι]

def volumeCost (hl : 0 < L) (z : Space hl ι) :=
  ∑ j, ∑ s, volumeTerm ‖angle hl z j s‖

theorem volume_product (z : Space hl ι) (h : ∀ j s, ‖angle hl z j s‖ ≤ 1) :
    exp (-volumeCost hl z) = ∏ j, ∏ s, sinc (‖angle hl z j s‖/2)^2 := by
  simp only [volumeCost,← sum_neg_distrib,exp_sum,volumeTerm,neg_neg]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro s _
  have he := sinc_lower (norm_nonneg (angle hl z j s))
  have hp : 0 < sinc (‖angle hl z j s‖/2) := by nlinarith [h j s,norm_nonneg (angle hl z j s)]
  exact exp_log (by positivity)

theorem volume_bound (z : Space hl ι) {d : ℝ} (hd : d ≤ 1)
    (h : ∀ j s, ‖angle hl z j s‖ ≤ d) :
    0 ≤ volumeCost hl z ∧ volumeCost hl z ≤ 2*((L:ℝ)^2*Fintype.card ι)*d^2 := by
  have e (j : ι) (s : Slot hl) := volume_term (norm_nonneg _) ((h j s).trans hd)
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun j _ => (e i j).1,?_⟩
  have hL : (Fintype.card (Slot hl):ℝ) = 2*L^2 := by
    have t : Fintype.card (Slot hl) = 2*L^2 := by
      rw [Fintype.card_sum,Haar.free_count hl,time_count]
      have : 0 < L^2 := by positivity
      omega
    exact_mod_cast t
  calc
    _ ≤ ∑ _j : ι, ∑ _s : Slot hl, d^2 := sum_le_sum fun j _ => sum_le_sum fun s _ =>
      (e j s).2.trans (pow_le_pow_left₀ (norm_nonneg _) (h j s) 2)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,hL]; ring

end Coordinates
end KSVacuum.Weak
