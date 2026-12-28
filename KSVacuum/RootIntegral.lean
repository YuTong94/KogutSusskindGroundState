import KSVacuum.HessianMetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Splitting the scalar inverse square root integral at one

Inversion of the parameter in the tail gives two compact integrals.
-/

noncomputable section
open Finset Real intervalIntegral
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]

theorem primary (ha : 0 < a) :
    (∫ t : ℝ in 0..1, (a+t^2)⁻¹) = (√a)⁻¹ * arctan (√a)⁻¹ := by
  have h : 0 < √a := by positivity
  have e (t : ℝ) : (a+t^2)⁻¹ = a⁻¹ * (1+(t/√a)^2)⁻¹ := by
    rw [div_pow,sq_sqrt ha.le,← mul_inv]
    congr 1
    field_simp
  simp_rw [e]
  rw [integral_const_mul,integral_comp_div (fun x : ℝ => (1+x^2)⁻¹) h.ne',
    integral_inv_one_add_sq,zero_div,one_div,arctan_zero,sub_zero,smul_eq_mul]
  field_simp
  rw [sq_sqrt ha.le]

theorem secondary (ha : 0 < a) :
    (∫ t : ℝ in 0..1, (t^2*a+1)⁻¹) = (√a)⁻¹ * arctan (√a) := by
  have h : 0 < √a := by positivity
  have e (t : ℝ) : (t^2*a+1)⁻¹ = (1+(t*√a)^2)⁻¹ := by
    rw [mul_pow,sq_sqrt ha.le,add_comm]
  simp_rw [e]
  rw [integral_comp_mul_right (fun x : ℝ => (1+x^2)⁻¹) h.ne',
    integral_inv_one_add_sq,zero_mul,one_mul,arctan_zero,sub_zero,smul_eq_mul]

theorem inverse_root (ha : 0 < a) :
    (∫ t : ℝ in 0..1, (a+t^2)⁻¹ + (t^2*a+1)⁻¹) = π/2 * (√a)⁻¹ := by
  rw [integral_add,primary ha,secondary ha,arctan_inv_of_pos (by positivity)]
  · ring
  · exact (Continuous.inv₀ (f:=fun t : ℝ => a+t^2) (by fun_prop) (fun t => by positivity)).intervalIntegrable (μ:=MeasureTheory.volume) 0 1
  exact (Continuous.inv₀ (f:=fun t : ℝ => t^2*a+1) (by fun_prop) (fun t => by positivity)).intervalIntegrable (μ:=MeasureTheory.volume) 0 1

end KSVacuum.Hessian
