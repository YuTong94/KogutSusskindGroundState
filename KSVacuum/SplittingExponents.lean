import KSVacuum.SimulationCeiling

/-!
# Simulation budgets for the two choices of transport time
-/

noncomputable section
namespace KSVacuum.Simulation

set_option maxRecDepth 8000

theorem split_bound {z M L A B : ℝ} {r n p : ℕ} (hz : 1 ≤ z) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (a : A ≤ M*z^474) (b : B ≤ L*z^474) (h : r*2+948+p ≤ n) :
    (2*(z^r)^2*A^2+z^r*B)/z^n ≤ (2*M^2+L)/z^p := by
  have hz' := zero_lt_one.trans_le hz
  have e : z^r*(L*z^474) ≤ L*z^(r*2+948) := by
    rw [mul_left_comm,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by omega)) hL
  have f : 2*(z^r)^2*A^2 ≤ 2*M^2*z^(r*2+948) := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA a 2)
      (by positivity : 0 ≤ 2*(z^r)^2)).trans_eq
    rw [pow_add,pow_mul,show 948 = 474*2 by decide,pow_mul z 474 2,mul_pow]
    ring
  calc
    _ ≤ (2*M^2+L)*z^(r*2+948)/z^n := by
      rw [add_mul]
      exact div_le_div_of_nonneg_right (add_le_add f
        ((mul_le_mul_of_nonneg_left b (by positivity)).trans e)) (by positivity)
    _ ≤ (2*M^2+L)*z^(r*2+948)/z^(r*2+948+p) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hz h)
    _ = _ := by rw [pow_add z (r*2+948),div_mul_eq_div_div,mul_div_cancel_right₀ _ (by positivity)]

theorem accumulated {z : ℝ} {n p a : ℕ} (hz : 1 ≤ z) (h : n+p ≤ a) :
    z^n * (1/z^a) ≤ 1/z^p := by
  have hz' := zero_lt_one.trans_le hz
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one
    (by positivity : 0 < z^(n+p)) (pow_le_pow_right₀ hz h)) (by positivity : 0 ≤ z^n)).trans_eq
  rw [pow_add,← mul_div_assoc,mul_one,div_mul_eq_div_div,div_self (by positivity)]

theorem simulation_budget {S : ℕ} {M L A B : ℝ} {r n i j p : ℕ}
    (hS : 2 ≤ S) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (a : A ≤ M*(S:ℝ)^474) (b : B ≤ L*(S:ℝ)^474)
    (hf : r*2+948+p ≤ n) (hi : r+p ≤ i) (hj : n+p ≤ j) :
    error ((S:ℝ)^r) A B (1/(S:ℝ)^i) (1/(S:ℝ)^j) (S^n) ≤
      (2+2*M^2+L)/(S:ℝ)^p := by
  have hz : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  rw [error,Nat.cast_pow]
  exact (add_le_add (add_le_add (accumulated hz hi) (split_bound hz hL hA a b hf))
    (accumulated hz hj)).trans_eq (by ring)

end KSVacuum.Simulation
