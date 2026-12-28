import KSVacuum.GaussianLaw

/-!
# A nonsingular square root for the residual normal law
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal InnerProductSpace
namespace KSVacuum.Initialization

variable {ι : Type} [Fintype ι]

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable [DecidableEq ι] {T : (EuclideanSpace ℝ ι) →ₗ[ℝ] (EuclideanSpace ℝ ι)} {l u : ℝ}

def squareRoot (T : (EuclideanSpace ℝ ι) →ₗ[ℝ] (EuclideanSpace ℝ ι)) := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (matrix T))

theorem Range.sqrt_pair (h : Range T l u) (x y : (EuclideanSpace ℝ ι)) :
    ⟪squareRoot T x,squareRoot T y⟫_ℝ = ⟪x,T y⟫_ℝ := by
  have r : IsSelfAdjoint (squareRoot T) := (CFC.sqrt_nonneg _).isSelfAdjoint.map _
  rw [← matrix_pair,← inner_toEuclideanCLM]
  conv_lhs => lhs; rw [← r.adjoint_eq]
  rw [ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def,squareRoot,← map_mul,CFC.sqrt_mul_sqrt_self _ h.semidefinite.nonneg]

theorem Range.sqrt_bijective (h : Range T l u) : Function.Bijective (squareRoot T).toLinearMap := by
  have k : Function.Injective (squareRoot T).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change squareRoot T x = 0 at hx
    exact h.zero (by rw [← h.sqrt_pair,hx,inner_zero_left])
  exact ⟨k,LinearMap.injective_iff_surjective.mp k⟩

def Range.factor (h : Range T l u) : (EuclideanSpace ℝ ι) ≃ₗ[ℝ] (EuclideanSpace ℝ ι) :=
  LinearEquiv.ofBijective _ h.sqrt_bijective

theorem Range.factor_map (h : Range T l u) :
    (stdGaussian (EuclideanSpace ℝ ι)).map h.factor = normal T := by
  simp only [normal,multivariateGaussian,zero_add]
  rfl

theorem Range.inverse_bound (h : Range T l u) (x : (EuclideanSpace ℝ ι)) :
    l*‖h.factor.symm x‖^2 ≤ ‖x‖^2 := by
  apply (h.lower _).trans_eq
  rw [← h.sqrt_pair]
  change ⟪h.factor (h.factor.symm x),h.factor (h.factor.symm x)⟫_ℝ = _
  rw [h.factor.apply_symm_apply,real_inner_self_eq_norm_sq]

end KSVacuum.Initialization
