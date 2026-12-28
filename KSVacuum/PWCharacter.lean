import KSVacuum.PWUnitary

/-!
# A real character formula for the spin projection kernel
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature.Hopf
variable {n : ℕ}

def trace (n : ℕ) (p : GroupQ) := ∑ r : At n, spin p r r

theorem trace_comm (n : ℕ) (p q : GroupQ) : trace n (p*q) = trace n (q*p) := by
  simp only [trace,spin_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

def shell (n : ℕ) (p q : GroupQ) : ℂ :=
  ∑ r : At n, ∑ s : At n, psi r s p * conj (psi r s q)

theorem shell_eq (n : ℕ) (p q : GroupQ) :
    shell n p q = ((n:ℂ)+1)*trace n (p*q⁻¹) := by
  have e : (Real.sqrt ((n:ℝ)+1):ℂ)^2 = (n:ℂ)+1 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [shell,trace,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← spin_pair,mul_sum]
  exact sum_congr rfl fun j _ => by rw [psi_spin,psi_spin,map_mul,Complex.conj_ofReal,← e]; ring

theorem shell_diagonal (n : ℕ) (p : GroupQ) : shell n p p = ((n:ℂ)+1)^2 := by
  rw [shell_eq,mul_inv_cancel]
  simp [trace,spin_one,At,sq]

theorem shell_bound (n : ℕ) (p q : GroupQ) : ‖shell n p q‖ ≤ ((n:ℝ)+1)^2 := by
  have h : ‖trace n (p*q⁻¹)‖ ≤ (n:ℝ)+1 := by
    apply (norm_sum_le _ _).trans
    exact (sum_le_sum (fun i _ => spin_bound i i _)).trans_eq (by simp [At])
  rw [shell_eq,norm_mul,sq]
  exact mul_le_mul ((norm_add_le _ _).trans_eq (by simp)) h (norm_nonneg _) (by positivity)

theorem shell_zero (p q : GroupQ) : shell 0 p q = 1 := by
  simp [shell,At,formula,occupation]

theorem shell_flip (n : ℕ) (p q : GroupQ) : conj (shell n p q) = shell n q p := by
  simp only [shell,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

end KSVacuum.Physical.PW
