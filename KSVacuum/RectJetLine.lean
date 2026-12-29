import KSVacuum.RectJetTaylor

/-!
# Evaluating the Fréchet Hessian along a line through the origin
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}

theorem compose_right {f : E → F} (g : G →L[ℝ] E) {x : G}
    (h : ContDiffAt ℝ n f (g x)) :
    iteratedFDeriv ℝ n (f ∘ g) x =
      (iteratedFDeriv ℝ n f (g x)).compContinuousLinearMap fun _ => g := by
  obtain ⟨s,b,k⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨S,r,o,a⟩ := mem_nhds_iff.mp b
  have e := o.preimage g.continuous
  have q := g.iteratedFDerivWithin_comp_right (k.mono r) o.uniqueDiffOn e.uniqueDiffOn a
    (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n e (show x ∈ g ⁻¹' S from a),
    iteratedFDerivWithin_of_isOpen n o a] at q
  exact q

theorem diagonal {f : E → ℝ} (h : ContDiffAt ℝ 2 f 0) (z : E) :
    iteratedDeriv 2 (fun t : ℝ => f (t • z)) 0 = fderiv ℝ (fderiv ℝ f) 0 z z := by
  let g := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  change iteratedDeriv 2 (f ∘ g) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,compose_right g (n := 2) (by simpa using h),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply]
  simp [g]

theorem hessian_limit {f : E → ℝ} (h : ContDiffAt ℝ 2 f 0) (z : E) (b : f 0 = 0)
    (p : HasDerivAt (fun t : ℝ => f (t • z)) 0 0)
    (r : Tendsto (fun t : ℝ => t⁻¹^2 * f (t • z)) (𝓝[≠] 0) (𝓝 L)) :
    fderiv ℝ f 0 z = 0 ∧ fderiv ℝ (fderiv ℝ f) 0 z z = 2*L := by
  have q := (hasDerivAt_id (0:ℝ)).smul_const z
  simp only [id_eq,one_smul] at q
  have d := (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 q
    (zero_smul ℝ z).symm
  refine ⟨d.unique p,?_⟩
  rw [← diagonal h]
  refine flat_second ?_ (by simpa using b) p r
  exact ContDiffAt.comp (f := fun t : ℝ => t • z) (g := f) (0:ℝ)
    (by simpa using h) (contDiffAt_id.smul contDiffAt_const)

end KSVacuum.Haar.Forest.Rect.Jets
