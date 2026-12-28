import KSVacuum.QuadraticVolume

/-!
# The inverse Jacobian is positive almost everywhere in the image
-/

noncomputable section
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal
namespace KSVacuum.Hessian

variable {I : Type} [Fintype I] {K : ℝ≥0} {s t : Set (I → ℝ)}
  {f g : (I → ℝ) → (I → ℝ)} {R : ℝ}

theorem jacobian_pos {L : ℝ≥0} (h : LipschitzOnWith L f s) (e : InjOn f s)
    (l : LipschitzOnWith K (back f s) (f '' s)) :
    ∀ᵐ w ∂volume, w ∈ f '' s → 0 < jacobian f s w := by
  let T := f '' s
  let a := back f s
  let D := fderivWithin ℝ a T
  let B := {w | w ∈ T ∧ DifferentiableWithinAt ℝ a T w ∧ (D w).det = 0}
  have u : volume (a '' B) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f:=a) (s:=B) (f':=D) _
      (fun w hw => hw.2.2)
    exact fun w hw => hw.2.1.hasFDerivWithinAt.mono (fun _ j => j.1)
  have p : a '' B ⊆ s := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hw.1
    rwa [show a (f x) = x from back_eq e hx]
  have q : B ⊆ f '' (a '' B) := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := hw.1
    exact ⟨a (f x),⟨f x,hw,rfl⟩,congrArg f (back_eq e hx)⟩
  have v := measure_mono_null q (null_image (h.mono p) u)
  have z : ∀ᵐ w ∂volume, w ∉ B := by simpa [ae_iff] using v
  filter_upwards [z,l.ae_differentiableWithinAt_of_mem (μ:=volume)] with w hw d ht
  exact abs_pos.mpr fun j => hw ⟨ht,d ht,j⟩

end KSVacuum.Hessian
