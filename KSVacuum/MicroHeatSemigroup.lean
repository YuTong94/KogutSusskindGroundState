import KSVacuum.MicroHeatAction

/-!
# Mass and semigroup of the one-link heat kernel for all positive times
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

theorem shell_symmetric (n : ℕ) (p q : GroupQ) : shell n p q = shell n q p := by
  rw [← shell_flip n p q,← shell_real n p q,Complex.conj_ofReal]

theorem damping_add (t s : ℝ) (n : ℕ) : damping (t+s) n = damping t n * damping s n := by
  rw [damping,neg_add,add_mul,exp_add]
  rfl

variable {t : ℝ} (ht : 0 < t)
include ht

theorem oneLink_left (p : GroupQ) : Continuous (oneLink t p) :=
  (radialKernel_continuous ht).comp (classAngle_continuous.comp
    (show Continuous (fun q : GroupQ => p*q⁻¹) by fun_prop))

theorem oneLink_right (q : GroupQ) : Continuous (fun p => oneLink t p q) :=
  (oneLink_left ht q).congr (oneLink_symmetric t q)

theorem shell_eigen (p q : GroupQ) (n : ℕ) :
    (∫ z, (oneLink t p z:ℂ) * shell n z q ∂probability) = (damping t n:ℂ) * shell n p q := by
  have a : Continuous (fun z => (oneLink t p z:ℂ)) :=
    Complex.continuous_ofReal.comp (oneLink_left ht p)
  have b (r s : At n) : Continuous
      (fun z => (oneLink t p z:ℂ) * psi r s z * conj (psi r s q)) :=
    (a.mul (continuous_psi r s)).mul continuous_const
  simp only [shell,mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun r _ => int_compact (continuous_finsetSum _ (fun s _ => b r s)))]
  refine sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ (fun s _ => int_compact (b r s))]
  exact sum_congr rfl fun s _ => by rw [integral_mul_const,oneLink_action ht]

theorem oneLink_mass (p : GroupQ) : (∫ z, oneLink t p z ∂probability) = 1 := by
  apply Complex.ofReal_injective
  simpa [shell_zero,damping,Test.weight,integral_complex_ofReal] using shell_eigen ht p 1 0

theorem oneLink_add {s : ℝ} (hs : 0 < s) (p q : GroupQ) :
    (∫ z, oneLink t p z * oneLink s z q ∂probability) = oneLink (t+s) p q := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  have a : Continuous (fun z => (oneLink s z q:ℂ)) :=
    Complex.continuous_ofReal.comp (oneLink_right hs q)
  apply (test_sum ht p a).unique
  refine (complex_sum (add_pos ht hs) p q).congr_fun fun n => ?_
  have b : (∫ z, shell n p z * (oneLink s z q:ℂ) ∂probability) =
      (damping s n:ℂ) * shell n p q := by
    simp_rw [mul_comm (shell n p _),shell_symmetric n p,oneLink_symmetric s _ q]
    rw [shell_eigen hs]
  rw [b,damping_add,Complex.ofReal_mul,mul_assoc]

end KSVacuum.Physical.PW.Micro
