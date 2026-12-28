import KSVacuum.StationaryChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Change of variables on a full-measure differentiability set
-/

noncomputable section
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal
namespace KSVacuum.Hessian

variable {I : Type} [Fintype I] {K : ℝ≥0} {s t : Set (I → ℝ)}
  {f g : (I → ℝ) → (I → ℝ)} {R : ℝ}

theorem null_image (h : LipschitzOnWith K f t) (e : volume t = 0) : volume (f '' t) = 0 := by
  have a := h.hausdorffMeasure_image_le (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
  rw [hausdorffMeasure_pi_real,e,mul_zero] at a
  exact nonpos_iff_eq_zero.mp a

theorem equal_ae (h : s ⊆ t) (e : volume (t \ s) = 0) : s =ᵐ[volume] t := by
  apply ae_iff.mpr
  apply measure_mono_null _ e
  intro x hx
  have z : ¬ (x ∈ s ↔ x ∈ t) := hx
  exact ⟨by by_contra q; exact z ⟨fun i => h i,fun i => (q i).elim⟩,
    fun hs => z ⟨fun i => h i,fun _ => hs⟩⟩

theorem image_ae (l : LipschitzOnWith K f s) (h : t ⊆ s) (e : volume (s \ t) = 0) :
    f '' t =ᵐ[volume] f '' s := by
  apply equal_ae (image_mono h)
  apply measure_mono_null _ (null_image (l.mono (sdiff_subset (t:=t))) e)
  rintro x ⟨⟨y,hy,rfl⟩,u⟩
  exact ⟨y,⟨hy,fun k => u ⟨y,k,rfl⟩⟩,rfl⟩

theorem substitute (hs : MeasurableSet s) (l : LipschitzOnWith K f s) (e : InjOn f s)
    (p : ∀ᵐ x ∂volume, x ∈ s → DifferentiableWithinAt ℝ f s x) (Z : (I → ℝ) → ℝ) :
    ∫ x in f '' s, Z x = ∫ x in s, |(fderivWithin ℝ f s x).det| * Z (f x) := by
  let v := {x | ¬ (x ∈ s → DifferentiableWithinAt ℝ f s x)}
  let t := s \ toMeasurable volume v
  have a : t ⊆ s := sdiff_subset
  have ht : MeasurableSet t := hs.diff (measurableSet_toMeasurable _ _)
  have q : volume (s \ t) = 0 := by
    have u : volume (toMeasurable volume v) = 0 := (measure_toMeasurable _).trans (ae_iff.mp p)
    exact measure_mono_null (fun x hx => by by_contra i; exact hx.2 ⟨hx.1,i⟩) u
  have d (x) (hx : x ∈ t) : HasFDerivWithinAt f (fderivWithin ℝ f s x) t x := by
    have w : x ∈ s → DifferentiableWithinAt ℝ f s x :=
      of_not_not (fun z => hx.2 (subset_toMeasurable volume v z))
    exact (w hx.1).hasFDerivWithinAt.mono a
  rw [← setIntegral_congr_set (image_ae l a q),← setIntegral_congr_set (equal_ae a q)]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume ht d (e.mono a) Z

end KSVacuum.Hessian
