import KSVacuum.GaussianLayer

/-!
# One linear term for a product of free Gaussian fiber integrals
-/

noncomputable section
open Finset Real
namespace KSVacuum.CircleLog
open Weak

variable {x A d α M a b : ℝ} {i n k : ℕ}
variable {J : Type} [Fintype J] [DecidableEq J]

variable (s : Finset ℕ) (p : ℕ → Layer α M a b)

def stack (k : ℕ) (O : ℕ → Rotation J) := ∏ i ∈ s, (p i).factor k (O i)

theorem stack_pos (hk : 0 < k) (O : ℕ → Rotation J) : 0 < stack s p k O :=
  prod_pos fun i _ => (p i).pos_factor hk _

theorem stack_slope (J : Type) [Fintype J] [DecidableEq J] :
    ∃ L : ℝ, ∀ k : ℕ, 0 < k → ∀ O : ℕ → Rotation J,
      |log (stack s p k O) - k*L| ≤ k * loss a b / 2 *
        ∑ i ∈ s, (p i).volume J * exp (-exponent α M a b * (p i).cells) := by
  choose L q using fun i => (p i).slope J
  refine ⟨∑ i ∈ s, L i,fun k hk O => ?_⟩
  rw [stack,log_prod (fun i _ => ((p i).pos_factor hk (O i)).ne'),mul_sum,
    ← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => q i k hk _))

structure Periods (J : Type) [Fintype J] (x A : ℝ) : Prop where
  lower : ∀ i ∈ s, R x ^ 2 + i ≤ (p i).cells
  upper : ∀ i ∈ s, (p i).volume J * x^2 ≤ A * ((p i).cells:ℝ)^3

variable {s p}

theorem uniform_slope (e : Periods s p J x A) (hA : 0 ≤ A) (hx : 0 < x)
    (hR : 6/exponent α M a b ≤ R x) :
    ∃ L : ℝ, ∀ k : ℕ, 0 < k → ∀ O : ℕ → Rotation J,
      |log (stack s p k O) - k*L| ≤ k * loss a b / 2 * (fee A (exponent α M a b) * x) := by
  obtain ⟨L,h⟩ := stack_slope s p J
  have r := (p 0).control.positive
  refine ⟨L,fun k hk O => (h k hk O).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (total s r.1 hx hR e.lower hA e.upper)
    (div_nonneg (mul_nonneg (by positivity) r.2.le) (by norm_num))

end KSVacuum.CircleLog
