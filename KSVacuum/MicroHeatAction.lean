import KSVacuum.MicroHeatShell

/-!
# Haar heat operator on every spin coefficient
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

theorem wave (t : ℝ) (p q : GroupQ) (n : ℕ) :
    (radialTerm t (classAngle (p*q⁻¹)) n:ℂ) = (damping t n:ℂ) * shell n p q := by
  rw [radialTerm,mul_assoc,← shell_angular,Complex.ofReal_mul,shell_real]

variable {t : ℝ} (ht : 0 < t)
include ht

theorem complex_sum (p q : GroupQ) :
    HasSum (fun n => (damping t n:ℂ) * shell n p q) (oneLink t p q:ℂ) :=
  (Complex.hasSum_ofReal.mpr (radialTerm_summable ht (classAngle (p*q⁻¹))).hasSum).congr_fun
    (fun n => (wave t p q n).symm)

theorem test_sum (p : GroupQ) {g : GroupQ → ℂ} (hg : Continuous g) :
    HasSum (fun n => (damping t n:ℂ) * ∫ z, shell n p z * g z ∂probability)
      (∫ z, (oneLink t p z:ℂ) * g z ∂probability) := by
  let f := fun n z => (damping t n:ℂ) * shell n p z * g z
  have c (n : ℕ) : Continuous (f n) :=
    (continuous_const.mul (shell_left n p)).mul hg
  have d (n : ℕ) : ∀ᵐ z ∂probability, ‖f n z‖ ≤ envelope t n * ‖g z‖ := by
    filter_upwards with z
    unfold f
    rw [norm_mul,← wave,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (radialTerm_bound ht.le le_rfl _ n) (norm_nonneg _)
  have e : Integrable (fun z => ∑' n, envelope t n * ‖g z‖) probability := by
    simp_rw [tsum_mul_right]
    exact int_compact (continuous_const.mul hg.norm)
  have k := hasSum_integral_of_dominated_convergence
    (F := f) (f := fun z => (oneLink t p z:ℂ) * g z)
    (fun n z => envelope t n * ‖g z‖) (fun n => (c n).aestronglyMeasurable) d
    (ae_of_all _ fun z => (envelope_summable ht).mul_right ‖g z‖) e
    (ae_of_all _ fun z => (complex_sum ht p z).mul_right (g z))
  refine k.congr_fun fun n => ?_
  simp only [f,mul_assoc,integral_const_mul]

theorem oneLink_action (p : GroupQ) {m : ℕ} (r s : At m) :
    (∫ z, (oneLink t p z:ℂ) * psi r s z ∂probability) =
      (damping t m:ℂ) * psi r s p := by
  apply (test_sum ht p (continuous_psi r s)).unique
  refine (hasSum_ite_eq m _).congr_fun fun n => ?_
  rw [shell_action]
  split <;> simp_all

end KSVacuum.Physical.PW.Micro
