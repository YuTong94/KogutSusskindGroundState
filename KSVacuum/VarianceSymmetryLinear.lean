import KSVacuum.RectGaugeTurn

/-!
# Simultaneous colour rotations annihilate the linear term in each scalar Taylor expansion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas

def axisFrame (i : Fin 3) : GroupQ :=
  ⟨axisQ i,by
    have t : star (axisQ i) = -axisQ i :=
      Quaternion.star_eq_neg.mpr (by fin_cases i <;> rfl)
    exact ⟨by rw [t,neg_mul,axisQ_sq,neg_neg],by rw [t,mul_neg,axisQ_sq,neg_neg]⟩⟩

theorem axis_rotation (i : Fin 3) (q : ℍ) :
    adj (axisFrame i) q = axisQ i * q * -axisQ i := by
  have u : axisQ i ≠ 0 := unit_ne (axisFrame i)
  have a : (axisQ i)⁻¹ = -axisQ i := by
    apply mul_left_cancel₀ u
    rw [mul_inv_cancel₀ u,mul_neg,axisQ_sq,neg_neg]
  change axisQ i * q * (axisQ i)⁻¹ = _
  rw [a]

theorem turn_average (x : Color) :
    x + turn (axisFrame 0) x + turn (axisFrame 1) x + turn (axisFrame 2) x = 0 := by
  apply embed_injective
  simp only [map_add,map_zero,turn_embed,axis_rotation]
  generalize h : embed x = q
  have b : q.re = 0 := h ▸ ExponentialDensity.embed_re x
  ext <;> simp [axisQ,b]

variable {I : Type} {F : (I → Color) → ℝ}

def simultaneous (h : GroupQ) : (I → Color) →L[ℝ] (I → Color) :=
  ContinuousLinearMap.pi fun i => (turn h).comp (ContinuousLinearMap.proj i)

theorem simultaneous_apply (h : GroupQ) (x : I → Color) (i : I) :
    simultaneous h x i = turn h (x i) := rfl

theorem invariant_form_zero (l : (I → Color) →L[ℝ] ℝ)
    (v : ∀ h x, l (simultaneous h x) = l x) : l = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have a : x + simultaneous (axisFrame 0) x + simultaneous (axisFrame 1) x +
      simultaneous (axisFrame 2) x = 0 := funext fun i => turn_average (x i)
  have u := congrArg l a
  rw [map_add,map_add,map_add,map_zero,v,v,v] at u
  change l x = 0
  linarith only [u]

theorem invariant_fderiv_zero (e : ∀ h, F ∘ simultaneous h =ᶠ[𝓝 0] F) :
    fderiv ℝ F 0 = 0 := by
  by_cases d : DifferentiableAt ℝ F 0
  · apply invariant_form_zero
    intro h x
    have a : DifferentiableAt ℝ F (simultaneous h (0 : I → Color)) := by rwa [map_zero]
    have t := (e h).fderiv_eq (𝕜 := ℝ)
    rw [(a.hasFDerivAt.comp 0 (simultaneous h).hasFDerivAt).fderiv,map_zero] at t
    exact congrArg (fun L : (I → Color) →L[ℝ] ℝ => L x) t
  exact fderiv_zero_of_not_differentiableAt d

end KSVacuum.Haar.Forest.Rect.Mesh
