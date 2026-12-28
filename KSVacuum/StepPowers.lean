import KSVacuum.SplittingExponents

/-!
# Time steps and precision for Section 6 of the revised Theorem 1 proof
-/

noncomputable section
namespace KSVacuum.Simulation

set_option maxRecDepth 8000

def steps (S : ℕ) := S^3048
def nodeTolerance (S : ℕ) := 1/(S:ℝ)^1040
def gateTolerance (S : ℕ) := 1/(S:ℝ)^3100

theorem step_length {S : ℕ} (hS : 2 ≤ S) : (S:ℝ)^1000 / steps S = 1/(S:ℝ)^2048 := by
  have s : 0 < (S:ℝ) := by exact_mod_cast (by omega : 0 < S)
  rw [steps,Nat.cast_pow,show 3048 = 1000+2048 by decide,pow_add,
    div_mul_eq_div_div,div_self (by positivity)]

theorem split_power {z M L A B : ℝ} (hz : 1 ≤ z) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (a : A ≤ M*z^474) (b : B ≤ L*z^474) :
    (2*(z^1000)^2*A^2+z^1000*B)/z^3048 ≤ (2*M^2+L)/z^100 :=
  split_bound hz hL hA a b (by decide)

theorem step_powers {S : ℕ} {M L A B : ℝ} (hS : 2 ≤ S) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (a : A ≤ M*(S:ℝ)^474) (b : B ≤ L*(S:ℝ)^474) :
    error ((S:ℝ)^1000) A B (nodeTolerance S) (gateTolerance S) (steps S) ≤
      (2+2*M^2+L)/(S:ℝ)^40 :=
  simulation_budget (r := 1000) (n := 3048) (i := 1040) (j := 3100) hS hL hA a b
    (by decide) (by decide) (by decide)

theorem short_step_length {S : ℕ} (hS : 2 ≤ S) :
    (S:ℝ)^530 / ((S^2030:ℕ):ℝ) = 1/(S:ℝ)^1500 := by
  have s : 0 < (S:ℝ) := by exact_mod_cast (by omega : 0 < S)
  rw [Nat.cast_pow,show 2030 = 530+1500 by decide,pow_add,
    div_mul_eq_div_div,div_self (by positivity)]

theorem short_step_powers {S : ℕ} {M L A B : ℝ} (hS : 2 ≤ S) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (a : A ≤ M*(S:ℝ)^474) (b : B ≤ L*(S:ℝ)^474) :
    error ((S:ℝ)^530) A B (1/(S:ℝ)^540) (1/(S:ℝ)^2040) (S^2030) ≤
      (2+2*M^2+L)/(S:ℝ)^10 :=
  simulation_budget hS hL hA a b (by decide) (by decide) (by decide)

end KSVacuum.Simulation
