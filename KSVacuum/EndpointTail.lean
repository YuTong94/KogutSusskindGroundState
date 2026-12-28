import KSVacuum.EndpointStep

/-!
# Geometric decay past the endpoint threshold

The index in this file is twice the spin. An increment of one reduces
the norm bound by a factor of two.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N m n k : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {x a b : ℝ}
  {h : TwoLevels (States hn j) a b}

def start (N : ℕ) (x : ℝ) := 2*(⌈Real.sqrt (6 * B N x / x)⌉₊ + 1)

theorem threshold_met (hx : 0 < x) (hz : start N x ≤ n) :
    3 * B N x ≤ x/2 * weight (n+1) := by
  have h₁ : Real.sqrt (6 * B N x / x) ≤ (n:ℝ)/2 := by
    refine (Nat.le_ceil _).trans ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show ⌈Real.sqrt (6 * B N x / x)⌉₊ * 2 ≤ n from by unfold start at hz; omega)
  have h₂ := (Real.sqrt_le_iff.mp h₁).2
  have h₃ := (div_le_iff₀ hx).mp (h₂.trans (half_sq n))
  linarith

theorem halves (hN : 2 ≤ N) (hx : 0 < x) (e : h.form = form hn hm j x 0)
    (hz : start N x ≤ n+1) : ‖tail (n+1) h.ground‖ ≤ 1/2 * ‖tail n h.ground‖ := by
  have bp : 0 < B N x := by unfold B; positivity
  have ha : 2 * B N x ≤ x/2 * weight (n+1+1) - a := by
    linarith only [threshold_met hx hz,bound_ground hx e]
  have f := (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (tail_step hN hx e n)
  apply le_of_mul_le_mul_left _ bp
  linarith

theorem exponential_tail (hN : 2 ≤ N) (hx : 0 < x) (e : h.form = form hn hm j x 0) (k : ℕ) :
    ‖tail (start N x + k) h.ground‖ ≤ (1/2:ℝ)^k := by
  induction k with
  | zero =>
    rw [Nat.add_zero,pow_zero]
    have k := squares (start N x) h.ground
    rw [h.unit] at k
    nlinarith [sq_nonneg ‖head (start N x) h.ground‖]
  | succ k ih =>
    rw [← Nat.add_assoc,pow_succ']
    exact (halves hN hx e (by omega)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem retained_mass (hN : 2 ≤ N) (hx : 0 < x) (e : h.form = form hn hm j x 0) (hk : 1 ≤ k) :
    1/2 ≤ ‖head (start N x + k) h.ground‖ := by
  have z := squares (start N x+k) h.ground
  rw [h.unit] at z
  have u : ‖tail (start N x + k) h.ground‖ ≤ 1/2 :=
    (exponential_tail hN hx e k).trans (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
  nlinarith [norm_nonneg (tail (start N x+k) h.ground),norm_nonneg (head (start N x+k) h.ground)]

end KSVacuum.Physical.Poly
