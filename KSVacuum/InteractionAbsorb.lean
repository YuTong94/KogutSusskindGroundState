import KSVacuum.InteractionOrder

/-!
# Absorbing tree-filling polynomials and logarithmic losses
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}

def cost (c : ℝ) (k : ℕ) := (k.factorial:ℝ) * exp c / c^k

theorem cost_pos (hc : 0 < C) (k : ℕ) : 0 < cost C k := by unfold cost; positivity

theorem polynomial (hc : 0 < C) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1+x)^k ≤ cost C k * exp (C*x) := by
  have hf : 0 < (k.factorial:ℝ) := by positivity
  have q := pow_div_factorial_le_exp (C*(1+x)) (by positivity) k
  rw [mul_pow,mul_add,mul_one,exp_add,div_le_iff₀ hf] at q
  rw [cost,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact q.trans_eq (by ring)

theorem absorb (h : 0 < α) (hp : 2 ≤ p) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((1+x)^2)^k * exp (α*x/p) ≤ cost (α/2) (2*k) * exp (α*x) := by
  rw [← pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (polynomial (by positivity : 0 < α/2) (2*k) hx)
    (exp_pos _).le)
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (cost_pos (by positivity) _).le
  rw [exp_le_exp]
  have e : α*x/p ≤ α*x/2 := by gcongr
  linarith

end KSVacuum.Local
