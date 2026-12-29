import KSVacuum.ArrayChartRelative

/-!
# Intertwining the fixed-coordinate and moving-frame Jacobians
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)
variable (f : (I → SU2) → (I → SU2))

theorem intertwine (a : Regular f (put g x)) (hx : f (put g x) ∈ region d (f g))
    (h : LinkBox d) :
    change (relative g f x) ∘ relative g f =ᶠ[𝓝 x]
      relative (put g x) f ∘ change x := by
  have p := (put_cont g).continuousAt (x := x)
  have q := a.continuous.comp p
  filter_upwards [p.eventually (region_mem h (put g x)),
    q.eventually ((region_open (f g) d).mem_nhds hx)] with y hy hz
  simp only [Function.comp_apply]
  rw [← change_eq (f g),← change_eq g,relative,relative,relative,put_read _ _ hx,
    put_read _ (f (put g y)) hz,put_read _ _ hy]

include h

theorem derivative_id (a : Regular f (put g x)) (hx : f (put g x) ∈ region d (f g)) :
    (diagonal (relative g f x)).comp (fderiv ℝ (relative g f) x) =
      (fderiv ℝ (relative (put g x) f) 0).comp (diagonal x) := by
  have b := (change_deriv (relative g f x)).comp (f := relative g f) x
    (relative_deriv h g x f a).hasFDerivAt
  have t : HasFDerivAt (relative (put g x) f) (fderiv ℝ (relative (put g x) f) 0) (change x x) := by
    rw [change_center]; exact a.deriv.hasFDerivAt
  exact b.unique ((t.comp x (change_deriv x)).congr_of_eventuallyEq (intertwine g x f a hx h))

theorem det_id (a : Regular f (put g x)) (hx : f (put g x) ∈ region d (f g)) :
    (diagonal (relative g f x)).det * (fderiv ℝ (relative g f) x).det =
      (fderiv ℝ (relative (put g x) f) 0).det * (diagonal x).det := by
  have d (u v : (I → Color) →L[ℝ] (I → Color)) : u.det * v.det = (u.comp v).det :=
    (LinearMap.det_comp u.toLinearMap v.toLinearMap).symm
  rw [d,d,derivative_id h g x f a hx]

end KSVacuum.Atlas.ArrayChart
