import KSVacuum.LogDensity

/-!
# One twist-independent slope, with an explicit exponentially small image error
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R S : ℝ → Matrix I I ℂ} {A : Matrix I I ℂ}
open Matrix
variable {H : ℤ → Square I}

def exponent (α M a b : ℝ) := rate α (budget M b) (1-a/b)
def loss (a b : ℝ) := constant (1-a/b)

namespace Fiber
variable (h : Fiber α M a b H)
include h

theorem positive : 0 < exponent α M a b ∧ 0 < loss a b :=
  ⟨rate_pos h.decay h.regular.budget h.regular.gap,constant_pos h.regular.gap⟩

theorem compare (r : 0 < T) (q : 0 < U) (s t : ℝ) :
    |density H T s - density H U t| ≤
      Fintype.card I * loss a b * exp (-exponent α M a b * (min T U:ℕ)) := by
  have e := h.regular.exponential r q s t
  rw [h.as_mean r,h.as_mean q,sub_sub_sub_cancel_left,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm] at e
  exact e

theorem common :
    ∃ L : ℝ, ∀ T : ℕ, 0 < T → ∀ s : ℝ, |density H T s - L| ≤
      Fintype.card I * loss a b * exp (-exponent α M a b * T) := by
  let f (n : ℕ) := density H (n+1) 0
  let B := (Fintype.card I:ℝ) * loss a b
  let q := exp (-exponent α M a b)
  have l : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos h.positive.1)
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le l
  have y : Tendsto (fun n : ℕ => B*q^(n+1)) atTop (𝓝 0) := by
    simpa using (t.comp (tendsto_add_atTop_nat 1)).const_mul B
  have c : CauchySeq f := by
    apply cauchySeq_of_le_tendsto_0' _ _ y
    intro n m e
    rw [Real.dist_eq]
    have u := h.compare (Nat.succ_pos n) (Nat.succ_pos m) 0 0
    rw [min_eq_left (by omega),mul_comm (-exponent _ _ _ _),exp_natCast_mul] at u
    exact u
  obtain ⟨L,u⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨L,fun T r s => ?_⟩
  apply le_of_tendsto ((tendsto_const_nhds (x := density H T s)).sub u).abs
  filter_upwards [eventually_ge_atTop T] with m hm
  have e := h.compare r (Nat.succ_pos m) s 0
  rw [min_eq_left (by omega)] at e
  exact e

theorem extensive :
    ∃ L : ℝ, ∀ T : ℕ, 0 < T → ∀ s : ℝ, |log ‖(twisted T s H).det‖ - T*L| ≤
      (T:ℝ) * Fintype.card I * loss a b * exp (-exponent α M a b * T) := by
  obtain ⟨L,g⟩ := h.common
  refine ⟨L,fun T r s => ?_⟩
  have w := mul_le_mul_of_nonneg_left (g T r s) (Nat.cast_nonneg (α:=ℝ) T)
  rw [show log ‖(twisted T s H).det‖ = T * density H T s by
    rw [density,mul_div_cancel₀ _ (by positivity : (T:ℝ) ≠ 0)],
    ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (T:ℝ))]
  simpa only [mul_assoc] using w

end Fiber
end KSVacuum.CircleLog
