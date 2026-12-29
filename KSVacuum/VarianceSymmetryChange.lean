import KSVacuum.VarianceSymmetryMatrix

/-!
# Relative determinants and local inverse maps under a common change of basis
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Hessian
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : E →L[ℝ] E} {F H : E → E} {x : E}

theorem intertwining_det (u : T.det ≠ 0)
    (a : DifferentiableAt ℝ F x) (b : DifferentiableAt ℝ H (T x))
    (e : T ∘ F =ᶠ[𝓝 x] H ∘ T) :
    (fderiv ℝ F x).det = (fderiv ℝ H (T x)).det := by
  have d (R S : E →L[ℝ] E) : R.det * S.det = (R.comp S).det :=
    (LinearMap.det_comp R.toLinearMap S.toLinearMap).symm
  have q := e.fderiv_eq (𝕜 := ℝ)
  rw [(T.hasFDerivAt.comp x a.hasFDerivAt).fderiv,
    (b.hasFDerivAt.comp x T.hasFDerivAt).fderiv] at q
  apply mul_left_cancel₀ u
  rw [mul_comm T.det (fderiv ℝ H (T x)).det,d,d,q]

end

open Hessian.Coordinates
variable {I : Type} [Fintype I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
variable {F H : (I → ℝ) → (I → ℝ)} {S : Set (I → ℝ)}

theorem tendsto_back (s : S ∈ 𝓝 0) (a : Set.InjOn F S) (z : F 0 = 0)
    (d : ContDiffAt ℝ ∞ F 0) {L : ℝ}
    (b : ∀ y ∈ S, ∀ x ∈ S, ‖y-x‖ ≤ L*‖F y-F x‖) :
    Tendsto (back F S) (𝓝 0) (𝓝 0) ∧ F '' S ∈ 𝓝 0 := by
  have t := smooth_back s a b d (by simp)
  have l := t.1.continuousAt.tendsto
  rw [back_eq a (mem_of_mem_nhds s),z] at l
  exact ⟨l,z ▸ t.2.1⟩

omit [Fintype I] in
theorem frame_inverse (s : S ∈ 𝓝 0) (a : Set.InjOn F S) (b : Set.InjOn H S)
    (v : Tendsto (back F S) (𝓝 0) (𝓝 0)) (w : F '' S ∈ 𝓝 0)
    (e : T ∘ F =ᶠ[𝓝 0] H ∘ T) :
    T ∘ back F S =ᶠ[𝓝 0] back H S ∘ T := by
  have t : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  filter_upwards [w,v.eventually e,(t.comp v).eventually s] with y hy he hs
  obtain ⟨x,hx,rfl⟩ := hy
  simp only [Function.comp_apply,back_eq a hx] at he hs ⊢
  rw [he,back_eq b hs]

end KSVacuum.Perturbed.Variance
