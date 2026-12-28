import KSVacuum.PWMoments

/-!
# An integer evaluator for single-link integrals with polynomial bit bounds
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Quadrature.Hopf

variable {r s t u : ℕ}

def evaluate (r s t u : ℕ) : ℕ × ℕ :=
  if r%2 = 0 ∧ s%2 = 0 ∧ t%2 = 0 ∧ u%2 = 0 then
    (factors 1 (r/2) * factors 1 (s/2) * factors 1 (t/2) * factors 1 (u/2),
      factors 4 (r/2+s/2+t/2+u/2))
  else (0,1)

theorem evaluate_eq (r s t u : ℕ) :
    moment r s t u = ((evaluate r s t u).1:ℝ) / (evaluate r s t u).2 := by
  unfold evaluate
  split_ifs with h
  · have i := moment_even (r/2) (s/2) (t/2) (u/2)
    rw [show 2*(r/2) = r by omega,show 2*(s/2) = s by omega,
      show 2*(t/2) = t by omega,show 2*(u/2) = u by omega] at i
    simpa only [Nat.cast_mul] using i
  · rw [moment_odd (by simp only [Nat.odd_iff]; omega)]
    simp

theorem factors_le {k n N : ℕ} (hk : k ≤ 4) (hn : n ≤ N) :
    factors k n ≤ (2^(4+2*N))^n := by
  calc
    _ ≤ ∏ _ ∈ range n, 2^(4+2*N) := by
      apply Finset.prod_le_prod
      intro j hj
      have := mem_range.mp hj
      exact le_trans (by omega : k+2*j ≤ 4+2*N) Nat.lt_two_pow_self.le
    _ = _ := by rw [prod_const,card_range]

def momentBits (N : ℕ) := (4+2*N)*N+1

theorem evaluate_bits {N : ℕ} (hle : r+s+t+u ≤ N) :
    0 < (evaluate r s t u).2 ∧
    (evaluate r s t u).1 < 2^momentBits N ∧ (evaluate r s t u).2 < 2^momentBits N := by
  have h {n : ℕ} (hn : n ≤ N) : (2^(4+2*N))^n < 2^momentBits N := by
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hn)
  unfold evaluate
  split_ifs
  · have h1 {j : ℕ} (hj : j ≤ N) := factors_le (by decide : 1 ≤ 4) hj
    refine ⟨factors_pos _ _ (by decide),?_,
      lt_of_le_of_lt (factors_le (by decide) (by omega : r/2+s/2+t/2+u/2 ≤ N)) (h (by omega))⟩
    have k := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (h1 (by omega : r/2 ≤ N)) (h1 (by omega : s/2 ≤ N))) (h1 (by omega : t/2 ≤ N)))
      (h1 (by omega : u/2 ≤ N))
    rw [← pow_add,← pow_add,← pow_add] at k
    exact lt_of_le_of_lt k (h (by omega))
  · exact ⟨Nat.zero_lt_one,Nat.two_pow_pos _,by simpa using h (Nat.zero_le N)⟩

def rationalMoment (r s t u : ℕ) : ℚ :=
  ((evaluate r s t u).1:ℚ) / (evaluate r s t u).2

theorem rationalMoment_spec (r s t u : ℕ) :
    (rationalMoment r s t u : ℝ) = moment r s t u := by
  rw [evaluate_eq]
  unfold rationalMoment
  push_cast
  rfl

end KSVacuum.Physical.PW
