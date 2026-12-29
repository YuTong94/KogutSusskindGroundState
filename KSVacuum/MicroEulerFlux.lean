import KSVacuum.MicroEulerAbsolute
import KSVacuum.MicroEulerCalibration

/-!
# Differentiating the boundary term for absolutely continuous variations
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open MeasureTheory
variable {w d : ℝ → ℍ} {a b : ℍ} {t : ℝ}

def boundaryFlux (w d : ℝ → ℍ) (t : ℝ) := flux t (w t) (d t)

theorem flux_diff (x : HasDerivAt w a t) (y : HasDerivAt d b t) :
    HasDerivAt (boundaryFlux w d) (fluxRate t (w t) (d t) a b) t := by
  have c : HasDerivAt (fun x : ℝ => 2*(x-1/2)) 2 t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).sub_const (1/2:ℝ)).const_mul 2
  exact ((x.inner ℝ y).const_mul 4).sub (c.mul (y.inner ℝ y))

theorem flux_absolute (x : AbsolutelyContinuousOnInterval w 0 1)
    (y : AbsolutelyContinuousOnInterval d 0 1) :
    AbsolutelyContinuousOnInterval (boundaryFlux w d) 0 1 := by
  have c : AbsolutelyContinuousOnInterval (fun t : ℝ => 2*(t-1/2)) 0 1 :=
    (show ContDiffOn ℝ 1 (fun t : ℝ => 2*(t-1/2)) (Set.uIcc 0 1) by
      fun_prop).absolutelyContinuousOnInterval
  exact ((absolute_inner x y).const_mul 4).sub (c.mul (absolute_inner y y))

theorem flux_cancel (x : AbsolutelyContinuousOnInterval w 0 1)
    (y : AbsolutelyContinuousOnInterval d 0 1) (h : d 0 = 0) (k : d 1 = 0) :
    (∫ t in (0:ℝ)..1, deriv (boundaryFlux w d) t) = 0 := by
  rw [(flux_absolute x y).integral_deriv_eq_sub]
  simp [boundaryFlux,flux,h,k]

end KSVacuum.Physical.MicroEuler
