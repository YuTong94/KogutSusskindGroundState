import KSVacuum.SimulationCeiling

/-!
# Total error for the manuscript step size and tolerances

The splitting term decays as S^(−22), and the derivative term
at least as fast. Both tolerances contribute S^(−10).
-/

noncomputable section
namespace KSVacuum.Simulation

set_option maxRecDepth 8000

def steps (S : ℕ) := S^2030
def nodeTolerance (S : ℕ) := 1/(S:ℝ)^540
def gateTolerance (S : ℕ) := 1/(S:ℝ)^2040

theorem step_length {S : ℕ} (hS : 2 ≤ S) : (S:ℝ)^530 / steps S = 1/(S:ℝ)^1500 := by
  have s : 0 < (S:ℝ) := by exact_mod_cast (by omega : 0 < S)
  rw [steps,Nat.cast_pow,show 2030 = 530+1500 by decide,pow_add,
    div_mul_eq_div_div,div_self (by positivity)]

theorem split_power {z M L A B : ℝ} (hz : 1 ≤ z) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (a : A ≤ M*z^474) (b : B ≤ L*z^474) :
    (2*(z^530)^2*A^2+z^530*B)/z^2030 ≤ (2*M^2+L)/z^10 := by
  have p := zero_lt_one.trans_le hz
  have e : z^530*(L*z^474) ≤ L*z^2008 := by
    rw [mul_left_comm,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) hL
  have f : 2*(z^530)^2*A^2 ≤ 2*M^2*z^2008 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA a 2)
      (by positivity : 0 ≤ 2*(z^530)^2)).trans_eq
    ring
  calc
    _ ≤ (2*M^2+L)*z^2008/z^2030 := by
      rw [add_mul]
      exact div_le_div_of_nonneg_right (add_le_add f
        ((mul_le_mul_of_nonneg_left b (by positivity)).trans e)) (by positivity)
    _ = (2*M^2+L)/z^22 := by
      rw [show 2030 = 2008+22 by decide,pow_add,div_mul_eq_div_div,
        mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hz (by decide))

theorem step_powers {S : ℕ} {M L A B : ℝ} (hS : 2 ≤ S) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (a : A ≤ M*(S:ℝ)^474) (b : B ≤ L*(S:ℝ)^474) :
    error ((S:ℝ)^530) A B (nodeTolerance S) (gateTolerance S) (steps S) ≤
      (2+2*M^2+L)/(S:ℝ)^10 := by
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have p := zero_lt_one.trans_le t
  have e (k : ℕ) : (S:ℝ)^k * (1/(S:ℝ)^(k+10)) = 1/(S:ℝ)^10 := by
    rw [pow_add,← mul_div_assoc,mul_one,div_mul_eq_div_div,div_self (by positivity)]
  rw [error,steps,Nat.cast_pow,nodeTolerance,gateTolerance,e 530,e 2030]
  exact (add_le_add_left (add_le_add_right (split_power t hL hA a b) _) _).trans_eq (by ring)

end KSVacuum.Simulation
