import KSVacuum.VarianceSymmetryMatrix

/-!
# Functional calculus and nonsingular inverse in an orthogonal coordinate frame
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Matrix Hessian
open scoped MatrixOrder
namespace Orthogonal
variable {I : Type} [Fintype I] [DecidableEq I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
  (h : Orthogonal T)

def rotateMatrix : Mat I ≃⋆ₐ[ℝ] Mat I :=
  (Unitary.conjStarAlgAut ℝ (Mat I)
    ⟨frameMatrix T,⟨mul_eq_one_comm.mp h.matrix_unit,h.matrix_unit⟩⟩).symm

include h

theorem rotateMatrix_apply (A : Mat I) :
    h.rotateMatrix A = (frameMatrix T)ᴴ * A * frameMatrix T := rfl

theorem rotateMatrix_inv (A : Mat I) :
    h.rotateMatrix (A⁻¹) = (h.rotateMatrix A)⁻¹ := by
  rw [h.rotateMatrix_apply,h.rotateMatrix_apply,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv h.matrix_unit,Matrix.inv_eq_left_inv h.matrix_unit,mul_assoc]

theorem rotateMatrix_cfc {A : Mat I} (p : A.IsHermitian) (f : ℝ → ℝ) :
    h.rotateMatrix (cfc f A) = cfc f (h.rotateMatrix A) := by
  have s : IsSelfAdjoint A := p
  have l : Continuous h.rotateMatrix := by
    simp_rw [show (⇑h.rotateMatrix) = fun X => (frameMatrix T)ᴴ * X * frameMatrix T
      from funext h.rotateMatrix_apply]
    exact (continuous_const.mul continuous_id).mul continuous_const
  exact StarAlgHomClass.map_cfc (S := ℝ) h.rotateMatrix f A
    (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop) l s (s.map h.rotateMatrix)

end Orthogonal

end KSVacuum.Perturbed.Variance
