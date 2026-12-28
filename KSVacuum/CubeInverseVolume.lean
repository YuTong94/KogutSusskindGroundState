import KSVacuum.CubeSubstitution
import Mathlib.Analysis.Calculus.Rademacher

/-!
# The inverse Jacobian formula for an injective change on a compact cube
-/

noncomputable section
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal
namespace KSVacuum.Hessian

variable {I : Type} [Fintype I] {K : ℝ≥0} {s t : Set (I → ℝ)}
  {f g : (I → ℝ) → (I → ℝ)} {R : ℝ}

def back (f : (I → ℝ) → (I → ℝ)) (s : Set (I → ℝ)) := Function.invFunOn f s

def jacobian (f : (I → ℝ) → (I → ℝ)) (s : Set (I → ℝ)) (w : I → ℝ) :=
  |(fderivWithin ℝ (back f s) (f '' s) w).det|

omit [Fintype I] in
theorem back_eq (e : InjOn f s) {x : I → ℝ} (hx : x ∈ s) :
    back f s (f x) = x := e.leftInvOn_invFunOn hx

theorem back_lip (e : InjOn f s)
    (v : ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ ≤ (K:ℝ)*‖f x-f y‖) :
    LipschitzOnWith K (back f s) (f '' s) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [back_eq e hx,back_eq e hy,dist_eq_norm_sub,dist_eq_norm_sub]
  exact v _ hx _ hy

theorem inverse_substitution (hs : IsCompact s) (l : ContinuousOn f s) (e : InjOn f s)
    (v : ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ ≤ (K:ℝ)*‖f x-f y‖)
    (Z : (I → ℝ) → ℝ) :
    ∫ x in s, Z x = ∫ w in f '' s, jacobian f s w * Z (back f s w) := by
  have b := back_lip e v
  have q : InjOn (back f s) (f '' s) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ p
    rw [back_eq e hx,back_eq e hy] at p
    rw [p]
  have r := substitute (hs.image_of_continuousOn l).measurableSet b q
    b.ae_differentiableWithinAt_of_mem Z
  rwa [show back f s '' (f '' s) = s from e.invFunOn_image (Subset.refl s)] at r

end KSVacuum.Hessian
