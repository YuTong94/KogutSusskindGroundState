import KSVacuum.MeshVolume
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Exact Gaussian volume with a finite real positive Hessian
-/

noncomputable section
open Finset Real MeasureTheory Matrix
open scoped MatrixOrder
namespace KSVacuum.CircleLog

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℝ} {r : ℝ}

def gaussian (r : ℝ) (A : Matrix I I ℝ) :=
  ∫ x : I → ℝ, exp (-(1/(2*r)) * (x ⬝ᵥ (A *ᵥ x)))

theorem factorize (h : A.PosDef) : ∃ B : Matrix I I ℝ, Bᵀ * B = A := by
  refine ⟨CFC.sqrt A,?_⟩
  have e : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  rw [← conjTranspose_eq_transpose_of_trivial,e.eq,CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg]

omit [DecidableEq I] in
theorem standard (hr : 0 < r) :
    (∫ x : I → ℝ, exp (-(1/(2*r)) * (x ⬝ᵥ x))) = (√(2*π*r))^Fintype.card I := by
  have q (x : I → ℝ) : exp (-(1/(2*r)) * (x ⬝ᵥ x)) =
      ∏ i, exp (-(1/(2*r)) * x i ^ 2) := by
    simp only [dotProduct,sq,mul_sum,exp_sum]
  simp_rw [q]
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => exp (-(1/(2*r))*x^2)),
    integral_gaussian,show π/(1/(2*r)) = 2*π*r by field_simp]

theorem gaussian_volume (h : A.PosDef) (hr : 0 < r) :
    gaussian r A = (√(2*π*r))^Fintype.card I / √A.det := by
  obtain ⟨B,q⟩ := factorize h
  have e : B.det^2 = A.det := by rw [← q,det_mul,det_transpose,sq]
  have w : B.det ≠ 0 := by
    intro v
    rw [v] at e
    linarith [h.det_pos]
  have l (x : I → ℝ) : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [← q,← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]
  have m := Oscillator.Mesh.substitute B.mulVecLin (by rw [det_mulVecLin]; exact w)
    (fun x => exp (-(1/(2*r)) * (x ⬝ᵥ x)))
  rw [standard hr,det_mulVecLin] at m
  simp_rw [mulVecLin_apply,l] at m
  rw [← e,Real.sqrt_sq_eq_abs,eq_div_iff (abs_ne_zero.mpr w),mul_comm]
  exact m.symm

theorem gaussian_log (h : A.PosDef) (hr : 0 < r) :
    log (gaussian r A) = Fintype.card I/2 * log (2*π*r) - log A.det / 2 := by
  have w := h.det_pos
  rw [gaussian_volume h hr,log_div (by positivity) (by positivity),log_pow,
    log_sqrt (by positivity),log_sqrt w.le]
  ring

end KSVacuum.CircleLog
