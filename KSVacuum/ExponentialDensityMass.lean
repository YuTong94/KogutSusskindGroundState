import KSVacuum.ExponentialDensityImages
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Comparing Haar mass in the two charts
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

open Set Real
open scoped Haar unitInterval
variable (p : Parameters) (x y : Color)
open Metric
open scoped ENNReal
variable {d : ℝ} (h : LinkBox d) {V S : Set Color}

include h

theorem image_meas (e : S ⊆ ball (0 : Color) d) (m : MeasurableSet S) :
    MeasurableSet (translate '' S) :=
  m.image_of_continuousOn_injOn translate_cont.continuousOn ((translate_inj h).mono e)

theorem image_mass (e : S ⊆ ball (0 : Color) d) (m : MeasurableSet S) :
    linkHaar (translate '' S) = ∫⁻ y in S, ENNReal.ofReal (haarJac d y) := by
  have a := image_meas h e m
  have u : translate '' S ⊆ linkPatch d (sample mid) := by
    rintro _ ⟨y,l,rfl⟩
    change rotate y * sample mid * (sample mid)⁻¹ ∈ patch d
    rw [mul_inv_cancel_right]
    exact h.mem_patch (mem_ball_zero_iff.mp (e l))
  have w : translate ⁻¹' (translate '' S) ∩ ball (0 : Color) d = S := by
    ext x
    constructor
    · rintro ⟨⟨y,t,k⟩,b⟩
      exact (translate_inj h (e t) b k) ▸ t
    exact fun t => ⟨⟨_,t,rfl⟩,e t⟩
  have l : MeasurePreserving translate (linkMeasure d)
      (linkHaar.restrict (linkPatch d (sample mid))) := h.translated _
  have t := l.measure_preimage a.nullMeasurableSet
  rw [Measure.restrict_apply a,inter_eq_self_of_subset_left u] at t
  rw [← t,
    linkMeasure,withDensity_apply _ (l.measurable a),Measure.restrict_restrict (l.measurable a),w]

theorem same_mass (a : Sheet d V) (e : S ⊆ V) (m : MeasurableSet S) :
    volume S = ∫⁻ y in fromCube '' S, ENNReal.ofReal (haarJac d y) := by
  have l := image_meas h (a.subset e) (a.meas e m)
  have t := project_law.measure_preimage m.nullMeasurableSet
  rw [Measure.restrict_apply m,inter_eq_self_of_subset_left (e.trans a.inside)] at t
  rw [← image_mass h (a.subset e) (a.meas e m),← sample_law.measure_preimage
    l.nullMeasurableSet,a.preimage e,t]

end KSVacuum.Atlas.ExponentialDensity
