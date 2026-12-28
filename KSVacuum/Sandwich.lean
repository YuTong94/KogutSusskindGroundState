import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Compression of a bounded operator by a linear isometry
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum
open ContinuousLinearMap
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def sandwich (U : E →ₗᵢ[ℂ] H) (A : H →L[ℂ] H) : E →L[ℂ] E :=
  (adjoint U.toContinuousLinearMap).comp (A.comp U.toContinuousLinearMap)

variable (U : E →ₗᵢ[ℂ] H) (A : H →L[ℂ] H)

theorem sandwich_right (v w : E) :
    ⟪v,sandwich U A w⟫_ℂ = ⟪U v,A (U w)⟫_ℂ :=
  adjoint_inner_right U.toContinuousLinearMap v _

theorem sandwich_left (v w : E) :
    ⟪sandwich U A v,w⟫_ℂ = ⟪A (U v),U w⟫_ℂ :=
  adjoint_inner_left U.toContinuousLinearMap w _

theorem sandwich_symmetric (hA : A.toLinearMap.IsSymmetric) :
    (sandwich U A).toLinearMap.IsSymmetric := by
  intro v w
  exact (sandwich_left U A v w).trans ((hA _ _).trans (sandwich_right U A v w).symm)

theorem sandwich_bound : ‖sandwich U A‖ ≤ ‖A‖ := by
  unfold sandwich
  apply (opNorm_comp_le _ _).trans
  have hu := U.norm_toContinuousLinearMap_le
  rw [adjoint.norm_map]
  apply (mul_le_of_le_one_left (norm_nonneg _) hu).trans
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)

theorem sandwich_sub (B : H →L[ℂ] H) : sandwich U (A-B) = sandwich U A - sandwich U B := by
  ext1 v
  exact map_sub (adjoint U.toContinuousLinearMap) _ _

theorem sandwich_lipschitz (B : H →L[ℂ] H) :
    ‖sandwich U A - sandwich U B‖ ≤ ‖A-B‖ := by
  rw [← sandwich_sub]
  exact sandwich_bound _ _

end KSVacuum
