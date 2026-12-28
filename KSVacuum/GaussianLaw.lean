import KSVacuum.SchurVariance
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Normal law with the prescribed operator covariance
-/

noncomputable section
open ProbabilityTheory MeasureTheory
open scoped InnerProductSpace
namespace KSVacuum.Initialization

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun ι ℝ)

def matrix (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := LinearMap.toMatrix b b T

def normal (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (matrix T)

instance (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) : IsGaussian (normal T) := by unfold normal; infer_instance

variable {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {l u : ℝ}

theorem Range.semidefinite (h : Range T l u) : (matrix T).PosSemidef := by
  apply (LinearMap.posSemidef_toMatrix_iff (EuclideanSpace.basisFun ι ℝ)).mpr
  refine ⟨h.symm, fun z => ?_⟩
  change 0 ≤ ⟪T z,z⟫_ℝ
  rw [h.symm]
  exact h.nonneg z

theorem matrix_pair (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (x y : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ (matrix T).mulVec y.ofLp = ⟪x,T y⟫_ℝ := by
  rw [← Matrix.inner_toEuclideanCLM]
  exact congrArg (fun L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι => ⟪x,L y⟫_ℝ)
    ((LinearMap.toMatrix b b).symm_apply_apply T)

theorem Range.cov (h : Range T l u) (x y : EuclideanSpace ℝ ι) :
    covarianceBilin (normal T) x y = ⟪x,T y⟫_ℝ := by
  rw [normal,covarianceBilin_multivariateGaussian h.semidefinite,matrix_pair]

theorem Range.marginal (h : Range T l u) (x : EuclideanSpace ℝ ι) :
    MeasurePreserving (fun z => ⟪x,z⟫_ℝ) (normal T)
      (gaussianReal 0 (⟪x,T x⟫_ℝ).toNNReal) := by
  have q := measurePreserving_inner_multivariateGaussian (μ := 0) h.semidefinite x
  rw [inner_zero_right,matrix_pair] at q
  exact q

end KSVacuum.Initialization
