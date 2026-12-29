import KSVacuum.VarianceSymmetryFrame
import KSVacuum.HessianChartFrame

/-!
# Transporting matrix square roots through an orthogonal frame
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Hessian.Coordinates
variable {I : Type} [Fintype I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
open Matrix Hessian
open scoped MatrixOrder
variable {A B : Mat I} {f g : (I → ℝ) → ℝ} {x : I → ℝ}

def frameMatrix (T : (I → ℝ) →L[ℝ] (I → ℝ)) : Mat I :=
  Matrix.of fun i j => T (axis j) i

theorem frame_action (T : (I → ℝ) →L[ℝ] (I → ℝ)) (x : I → ℝ) :
    frameMatrix T *ᵥ x = T x := by
  funext i
  exact linear_sum ((ContinuousLinearMap.proj i).comp T) x

theorem adjoint_action (T : (I → ℝ) →L[ℝ] (I → ℝ)) (x : I → ℝ) :
    (frameMatrix T)ᴴ *ᵥ x = pullVector T x := by
  funext i
  simp only [mulVec,dotProduct,frameMatrix,Matrix.conjTranspose_apply,Matrix.of_apply,
    star_trivial,pullVector]
  exact sum_congr rfl fun j _ => mul_comm _ _

namespace Orthogonal
variable (h : Orthogonal T)
include h

theorem matrix_unit [DecidableEq I] : frameMatrix T * (frameMatrix T)ᴴ = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,adjoint_action,frame_action,h.right_inverse,one_mulVec]

theorem determinant_ne : T.det ≠ 0 := by
  have e := congrArg Matrix.det h.matrix_unit
  rw [Matrix.det_mul,Matrix.det_one] at e
  have w : LinearMap.toMatrix' T.toLinearMap = frameMatrix T := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  change T.toLinearMap.det ≠ 0
  rw [← LinearMap.det_toMatrix',w]
  intro b
  rw [b,zero_mul] at e
  exact zero_ne_one e

theorem square_root [DecidableEq I] (p : A.PosDef) :
    CFC.sqrt ((frameMatrix T)ᴴ * A * frameMatrix T) =
      (frameMatrix T)ᴴ * CFC.sqrt A * frameMatrix T := by
  have s := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  apply CFC.sqrt_unique _ (s.conjTranspose_mul_mul_same (frameMatrix T)).nonneg
  have u := h.matrix_unit
  generalize frameMatrix T = D at u ⊢
  rw [mul_assoc,← mul_assoc D,← mul_assoc D,u,one_mul,
    mul_assoc Dᴴ (CFC.sqrt A),← mul_assoc (CFC.sqrt A),
    CFC.sqrt_mul_sqrt_self _ p.posSemidef.nonneg]
  exact (mul_assoc _ _ _).symm

theorem root_action [DecidableEq I] (p : A.PosDef)
    (v : B = (frameMatrix T)ᴴ * A * frameMatrix T) (x : I → ℝ) :
    T (CFC.sqrt B *ᵥ x) = CFC.sqrt A *ᵥ T x := by
  rw [v,h.square_root p,← mulVec_mulVec,← mulVec_mulVec,frame_action,adjoint_action,
    h.right_inverse]

end Orthogonal

end KSVacuum.Perturbed.Variance
