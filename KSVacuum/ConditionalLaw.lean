import KSVacuum.GaussianLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The sequential Gaussian sampler

Subtracting the predicted mean leaves a scalar normal independent
of all earlier coordinates. The two laws factor exactly.
-/

noncomputable section
open ProbabilityTheory MeasureTheory
open scoped InnerProductSpace
namespace KSVacuum.Initialization

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {l u : ℝ}
  {V : Submodule ℝ (EuclideanSpace ℝ ι)} {e a : EuclideanSpace ℝ ι}

theorem Regression.independent (r : Regression T V e a) (h : Range T l u) :
    IndepFun V.orthogonalProjectionOnto (fun z => ⟪e-a,z⟫_ℝ) (Initialization.normal T) := by
  have k : HasGaussianLaw (fun z => (V.orthogonalProjectionOnto z,⟪e-a,z⟫_ℝ)) (Initialization.normal T) :=
    IsGaussian.hasGaussianLaw_id.map_fun (V.orthogonalProjectionOnto.prod (innerSL ℝ (e-a)))
  apply k.indepFun_of_covariance_inner
  intro x y
  have p : (fun z => ⟪y,⟪e-a,z⟫_ℝ⟫_ℝ) = fun z => ⟪y • (e-a),z⟫_ℝ := by
    ext z
    rw [real_inner_smul_left,Real.inner_apply,mul_comm]
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,p]
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,h.cov,map_smul,real_inner_smul_right,
    (Submodule.mem_orthogonal _ _).mp r.normal x.val x.property,mul_zero]

theorem Regression.factor (r : Regression T V e a) (h : Range T l u) :
    MeasurePreserving (fun z => (V.orthogonalProjectionOnto z,⟪e,z⟫_ℝ-⟪a,z⟫_ℝ))
      (Initialization.normal T) (((Initialization.normal T).map V.orthogonalProjectionOnto).prod
        (gaussianReal 0 (variance T e a).toNNReal)) := by
  simp_rw [← inner_sub_left]
  have g := h.marginal (e-a)
  refine ⟨V.orthogonalProjectionOnto.continuous.measurable.prodMk g.measurable,?_⟩
  rw [IndepFun.map_prod_eq_prod_map_map V.orthogonalProjectionOnto.continuous.measurable.aemeasurable
    g.measurable.aemeasurable (r.independent h),g.map_eq]
  rfl

end KSVacuum.Initialization
