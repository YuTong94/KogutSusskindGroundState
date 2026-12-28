import KSVacuum.InteractionAbsorb

/-!
# Geometric decay with one logarithm per tensor leg

The estimate only uses the lower bound on the product of nominal pitches.
It includes the exceptional first pitch on unequal grids.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}

def factor (j k : ℕ) (p : ℝ) := p^4 / p^(j+2*k) * (1+log p)^k

theorem sqrt_gain (hp : 2^n ≤ p) :
    exp (1/2*log p) ≤ p * (3/4)^n := by
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have h : ((4/3:ℝ)^n)^2 ≤ p := by
    rw [← pow_mul,mul_comm n, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : ((4/3:ℝ)^2) ≤ 2) n).trans hp
  rw [show (3/4:ℝ) = (4/3:ℝ)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),← sq_le_sq₀ (by positivity) hp'.le,mul_pow,← exp_natCast_mul]
  norm_num
  rw [show 2*(1/2*log p) = log p by ring,exp_log hp',sq p]
  gcongr

theorem geometric (h : Listed j k) (q : (j,k) ≠ (0,2)) (hp : 2^n ≤ p) :
    factor j k p ≤ cost (1/2) k * (3/4)^n := by
  have l : 1 ≤ p := le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hp
  have hp' : 0 < p := by linarith
  have a := polynomial (by norm_num : (0:ℝ) < 1/2) k (log_nonneg l)
  have b : p^4 / p^(j+2*k) ≤ p⁻¹ := by
    have w := pow_le_pow_right₀ l (h.first q)
    rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ hp']
    exact w
  have c := cost_pos (by norm_num : (0:ℝ) < 1/2) k
  calc
    factor j k p ≤ p⁻¹ * (cost (1/2) k * exp (1/2*log p)) :=
      mul_le_mul b a (pow_nonneg (by linarith [log_nonneg l]) _) (by positivity)
    _ ≤ p⁻¹ * (cost (1/2) k * (p * (3/4)^n)) := by gcongr; exact sqrt_gain hp
    _ = _ := by field_simp

theorem series (n : ℕ) : ∑ i ∈ range n, (3/4:ℝ)^i ≤ 4 := by
  have w : ∑ i ∈ range n, (3/4:ℝ)^i = 4*(1-(3/4:ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [w]
  linarith [show 0 ≤ (3/4:ℝ)^n by positivity]

end KSVacuum.Local
