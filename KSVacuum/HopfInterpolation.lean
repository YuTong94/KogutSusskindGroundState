import KSVacuum.FourierTable
import KSVacuum.LinkPolynomials

/-!
# Coefficient and variation bounds from a finite Fourier table on the unit circle
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Measurement Fourier Finset Polynomial
open scoped ComplexConjugate
variable {m : ℕ} {p : Polynomial ℂ} {b : ℝ} {z w : ℂ}

def root (j : Fin m) := Fourier.turn (Fourier.offset 0 j)

theorem root_norm (j : Fin m) : ‖root j‖ = 1 := norm_turn _

theorem mode_eval (hp : p.natDegree < m) (j : Fin m) :
    p.eval (root j) = ∑ i : Fin m, p.coeff i * mode 0 j i := by
  rw [eval_eq_sum_range' hp,← Fin.sum_univ_eq_sum_range]
  simp only [root,mode,turn_nat]

theorem coeff_formula (hp : p.natDegree < m) (i : Fin m) :
    (∑ j : Fin m, p.eval (root j) * conj (mode 0 j i)) = p.coeff i * m := by
  simp_rw [mode_eval hp,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,orthogonal]
  simp

theorem coeff_bound (hp : p.natDegree < m) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ b)
    (i : Fin m) : ‖p.coeff i‖ ≤ b := by
  have e : 0 < m := by omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ))
  rw [← Complex.norm_natCast,← norm_mul,← coeff_formula hp]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (g := fun _ => b) ?_).trans_eq ?_
  · intro j _
    rw [norm_mul,RCLike.norm_conj,mode,norm_turn,mul_one]
    exact h _ (root_norm j)
  simp [mul_comm]

theorem unit_power (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖z^n-w^n‖ ≤ n * ‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (w^n*z) _).trans
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,norm_pow,hz,hw,one_pow,mul_one,one_mul]
    exact add_le_add ih le_rfl

theorem polynomial_bound (hp : p.natDegree < m) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ b)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖p.eval z - p.eval w‖ ≤ m^2 * b * ‖z-w‖ := by
  rw [eval_eq_sum_range' hp,eval_eq_sum_range' hp,← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (g := fun _ => b * (m * ‖z-w‖)) ?_).trans_eq ?_
  · intro i _
    rw [← mul_sub,norm_mul]
    have k := coeff_bound hp h i
    exact mul_le_mul k ((unit_power hz hw _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast i.isLt.le) (norm_nonneg _))) (norm_nonneg _) ((norm_nonneg _).trans k)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end KSVacuum.Quadrature.Hopf
