import KSVacuum.CoverKernelCorrection
import KSVacuum.VarianceRootLogJacobi

/-!
# Jacobian logarithm on the cover and the finite trace discrepancy
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Perturbed.Variance.Roots
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {t : ℝ}

variable [DecidableEq I] [Fintype I] {q : Period X I}
variable (a : Rows G α C A) (h : C < 1) (j : q.Compatible A)

variable {M N : Mat I}

theorem blend_factor {K : Mat I} (e : N-M = M*K) (t : ℝ) :
    blend M N t = M * pencil K t 1 := by
  rw [blend,eq_add_of_sub_eq e,pencil,Matrix.mul_add,Matrix.mul_smul,
    one_smul,mul_one,smul_add,sub_smul,one_smul]
  abel

namespace Rows
variable (d : M.det ≠ 0) (e : N-M = M*q.matrix A)
include a h j d e

theorem near_segment (t : ℝ) (v : t ∈ Set.Icc (0:ℝ) 1) : (blend M N t).det ≠ 0 := by
  rw [blend_factor e,Matrix.det_mul]
  exact mul_ne_zero d (a.near_inverse h j v).1

variable [Countable X]

theorem jacobi_matrix : q.matrix (correction A) = logCorrection M N := by
  rw [a.correction_matrix h j,logCorrection]
  ext i k
  simp only [Hessian.integral,Matrix.of_apply]
  apply intervalIntegral.integral_congr
  intro t _
  change ((pencil (q.matrix A) t 1)⁻¹ * q.matrix A) i k = ((blend M N t)⁻¹ * (N-M)) i k
  rw [blend_factor e,Matrix.mul_inv_rev,e,mul_assoc,← mul_assoc M⁻¹ M,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d),one_mul]

theorem jacobi_trace (s : q.Separated G P) :
    |log |N.det| - log |M.det| - q.fundamental (correction A)| ≤
      Fintype.card I * (exp (-α*P) * ((1-C)⁻¹*C)) := by
  rw [← log_correction (a.near_segment h j d e),← a.jacobi_matrix h j d e]
  exact q.trace_bound (a.correction_rows h) s

theorem jacobi_entry (s : q.Separated G P) (i : I) :
    |logCorrection M N i i - ∑' n, coefficient n *
      power A (n+1) (q.lift i) (q.lift i)| ≤ exp (-α*P) * ((1-C)⁻¹*C) := by
  rw [← a.jacobi_matrix h j d e,← a.correction_series h]
  exact q.diagonal_bound (a.correction_rows h) s i

end Rows

end KSVacuum.Hessian.Cover
