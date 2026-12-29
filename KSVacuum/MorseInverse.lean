import KSVacuum.CubeInverseVolume
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Coercivity of the derivative from the lower metric bound
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {s : Set E} {x : E} {C : ℝ} {D : E →L[ℝ] E}

theorem derivative_lower (hs : s ∈ 𝓝 x)
    (h : ∀ y ∈ s, ∀ z ∈ s, ‖y-z‖ ≤ C*‖f y-f z‖)
    (hd : HasFDerivAt f D x) (v : E) : ‖v‖ ≤ C*‖D v‖ := by
  let g := fun t : ℝ => x + t • v
  have hg : HasDerivAt g v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have gz : g 0 = x := by simp [g]
  have hd' : HasFDerivAt f D (g 0) := gz.symm ▸ hd
  have eg : ∀ᶠ t in 𝓝[≠] (0:ℝ), g (0+t) ∈ s := by
    simp only [zero_add]
    exact (hg.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (g 0), y ∈ s by
      rw [gz]; exact hs)).filter_mono nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hg.tendsto_slope_zero.norm
    ((hd'.comp_hasDerivAt _ hg).tendsto_slope_zero.norm.const_mul C)
  filter_upwards [eg] with t ht
  simp only [Function.comp_apply,norm_smul]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h _ ht _ (gz.symm ▸ mem_of_mem_nhds hs)) (norm_nonneg _)

theorem derivative_invertible [FiniteDimensional ℝ E] (hs : s ∈ 𝓝 x)
    (h : ∀ y ∈ s, ∀ z ∈ s, ‖y-z‖ ≤ C*‖f y-f z‖)
    (hd : DifferentiableAt ℝ f x) :
    ∃ L : E ≃L[ℝ] E, HasFDerivAt f (L : E →L[ℝ] E) x := by
  let A := (fderiv ℝ f x).toLinearMap
  have p : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change fderiv ℝ f x v = 0 at hv
    have a := derivative_lower hs h hd.hasFDerivAt v
    rw [hv,norm_zero,mul_zero] at a
    exact norm_le_zero_iff.mp a
  exact ⟨(LinearEquiv.ofBijective A ⟨p,LinearMap.injective_iff_surjective.mp p⟩
    ).toContinuousLinearEquiv,hd.hasFDerivAt⟩

end KSVacuum.Hessian
