import KSVacuum.ConditionalLaw

/-!
# Integrating one coordinate conditional on a subspace
-/

noncomputable section
open ProbabilityTheory MeasureTheory
open scoped InnerProductSpace NNReal
namespace KSVacuum.Initialization

theorem translate_noise (f : ℝ → ℝ) (hf : Measurable f) (m : ℝ) (v : ℝ≥0) :
    (∫ y, f (y+m) ∂gaussianReal 0 v) = ∫ y, f y ∂gaussianReal m v := by
  rw [← integral_map (measurable_add_const m).aemeasurable hf.aestronglyMeasurable,
    gaussianReal_map_add_const,zero_add]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {l u : ℝ}
  {V : Submodule ℝ (EuclideanSpace ℝ ι)} {e a : EuclideanSpace ℝ ι}

theorem Regression.integral (r : Regression T V e a) (h : Range T l u)
    (f : V × ℝ → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
    let μ := Initialization.normal T
    let P := V.orthogonalProjectionOnto
    let g := fun z => ∫ y, f (P z,y) ∂gaussianReal ⟪a,z⟫_ℝ (variance T e a).toNNReal
    (∫ z, f (P z,⟪e,z⟫_ℝ) ∂μ) = (∫ z, g z ∂μ) ∧ Integrable g μ := by
  intro μ P g
  let a' : V := ⟨a,r.belongs⟩
  let ν := gaussianReal 0 (variance T e a).toNNReal
  let F : V × ℝ → ℝ := fun z => f (z.1,z.2 + ⟪a',z.1⟫_ℝ)
  have mF : Measurable F := hf.comp (measurable_fst.prodMk (by fun_prop))
  have iF : Integrable F ((μ.map P).prod ν) :=
    Integrable.of_bound mF.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hb _)
  have mp := P.continuous.measurable
  have eq (x) : ⟪a',P x⟫_ℝ = ⟪a,x⟫_ℝ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left a' x
  have eg : g = fun z => ∫ y, F (P z,y) ∂ν := by
    funext z
    simp only [F,eq]
    exact (translate_noise (fun y => f (P z,y)) (hf.comp (by fun_prop : Measurable
      (fun y => (P z,y)))) _ _).symm
  rw [eg]
  refine ⟨?_,(integrable_map_measure iF.integral_prod_left.aestronglyMeasurable mp.aemeasurable).mp
    iF.integral_prod_left⟩
  have k := r.factor h
  have t : (∫ z, F z ∂(μ.map P).prod ν) =
      ∫ z, F (P z,⟪e,z⟫_ℝ-⟪a,z⟫_ℝ) ∂μ := by
    rw [show (μ.map P).prod ν = _ from k.map_eq.symm,integral_map k.measurable.aemeasurable
      mF.aestronglyMeasurable]
  rw [integral_prod _ iF,integral_map mp.aemeasurable iF.integral_prod_left.aestronglyMeasurable] at t
  simpa only [F,eq,sub_add_cancel] using t.symm

end KSVacuum.Initialization
