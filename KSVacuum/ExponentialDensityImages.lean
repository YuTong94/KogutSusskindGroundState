import KSVacuum.ExponentialDensitySheet

/-!
# Both parameterizations give the same measurable link images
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

def translate (x : Color) := rotate x * sample mid

theorem translate_cont : Continuous translate := continuous_rotate.mul continuous_const

theorem translate_inj (b : LinkBox d) : InjOn translate (ball (0 : Color) d) := by
  intro x hx y hy e
  have v : rotate x = rotate y := mul_right_cancel e
  rw [mem_ball,dist_zero_right] at hx hy
  rw [← b.inverse x hx,← b.inverse y hy,v]

theorem translate_same (a : Sheet d V) (e : project p ∈ V) :
    translate (fromCube (project p)) = sample p := by
  have u : gap (sample p * (sample mid)⁻¹) < Chart.width/4 := by
    rw [gap,← atMid_sample]
    exact a.local_gap _ e
  rw [translate,fromCube_sample,rotate_angle u,inv_mul_cancel_right]

theorem Sheet.preimage (a : Sheet d V) (e : S ⊆ V) :
    sample ⁻¹' (translate '' (fromCube '' S)) = project ⁻¹' S := by
  ext p
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,t⟩
    obtain ⟨q,rfl⟩ := project_onto x (a.inside (e hx))
    rw [translate_same q a (e hx)] at t
    have w : ambient (project p) = ambient (project q) := by
      rw [ambient_sample,ambient_sample,t]
    exact mem_preimage.mpr ((a.unique _ (e hx) p w).symm ▸ hx)
  intro hp
  exact ⟨_,⟨_,hp,rfl⟩,translate_same _ a (e hp)⟩

theorem Sheet.subset (a : Sheet d V) (e : S ⊆ V) : fromCube '' S ⊆ ball (0 : Color) d := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball,dist_zero_right]
  exact a.chart x (e hx)

theorem Sheet.meas (a : Sheet d V) (e : S ⊆ V) (m : MeasurableSet S) :
    MeasurableSet (fromCube '' S) :=
  m.image_of_continuousOn_injOn
    (fun x hx => (a.smooth x (e hx)).continuousAt.continuousWithinAt) (a.injective.mono e)

end KSVacuum.Atlas.ExponentialDensity
