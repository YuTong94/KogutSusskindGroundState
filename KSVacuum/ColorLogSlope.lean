import KSVacuum.TwistedPositive

/-!
# Extensive terms in the real log determinant and log Gaussian normalization
-/

noncomputable section
open Finset Matrix
namespace KSVacuum.CircleLog
open Uneven.Slab _root_.Unitary
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T : ℕ} {α M a b r : ℝ}

variable {O : Rotation J} {U : unitary (Square J)} {θ : J → ℝ} {z : ℤ → ℝ}
variable {H : Kernel I}
open Real

namespace Fiber
variable (h : Fiber α M a b (complexKernel H))
include h

theorem real_slope (J : Type) [Fintype J] [DecidableEq J] :
    ∃ L : ℝ, ∀ T : ℕ, 0 < T → ∀ O : Rotation J,
      |log (spatial T O H).det - T*L| ≤
        T * (Fintype.card I:ℝ) * (Fintype.card J:ℝ) * loss a b * exp (-exponent α M a b * T) := by
  obtain ⟨L,p⟩ := h.extensive
  refine ⟨Fintype.card J*L,fun T ht O => ?_⟩
  obtain ⟨U,θ,q⟩ := oriented O
  change BasisOf O U θ at q
  have e := q.logdet ht h
  rw [abs_of_pos (h.positive_spatial ht O).det_pos] at e
  have v := sum_le_sum (s:=univ) (fun j _ => p T ht (θ j/T))
  have w := (abs_sum_le_sum_abs _ _).trans v
  rw [sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at w
  rw [e,mul_left_comm (T:ℝ),show T * (Fintype.card I:ℝ) * (Fintype.card J:ℝ) * loss a b *
    exp (-exponent α M a b * T) = (Fintype.card J:ℝ) * (T * (Fintype.card I:ℝ) * loss a b *
    exp (-exponent α M a b * T)) by ring]
  exact w

theorem gaussian_slope (hr : 0 < r) (J : Type) [Fintype J] [DecidableEq J] :
    ∃ L : ℝ, ∀ T : ℕ, 0 < T → ∀ O : Rotation J,
      |log (gaussian r (spatial T O H)) - T*L| ≤
        T * (Fintype.card I:ℝ) * (Fintype.card J:ℝ) * loss a b * exp (-exponent α M a b * T) / 2 := by
  obtain ⟨L,p⟩ := h.real_slope J
  refine ⟨((Fintype.card I:ℝ) * (Fintype.card J:ℝ) * log (2*π*r) - L)/2,
    fun T ht O => ?_⟩
  rw [gaussian_log (h.positive_spatial ht O) hr, Fintype.card_prod,
    Fintype.card_prod,Fintype.card_fin]
  push_cast
  rw [show (Fintype.card I:ℝ) * T * Fintype.card J / 2 * log (2*π*r) -
      log (spatial T O H).det / 2 - T * ((Fintype.card I * (Fintype.card J:ℝ) *
      log (2*π*r) - L)/2) = -(log (spatial T O H).det - T*L) / 2 by ring,
    abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (p T ht O) (by norm_num)

end Fiber
end KSVacuum.CircleLog
