import KSVacuum.MicroEulerCompetitor

/-!
# Cancellation of the boundary term for competitors with the same endpoints
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B : RealField N M} {p w a v : RealPath N M} {z : SpeedField N M}

def boundary (p w v : RealPath N M) (e : SpatialEdge N M) (t : ℝ) :=
  boundaryFlux (fun x => extend w x e) (fun x => extend v x e - extend p x e) t

def charge (p w v : RealPath N M) (t : ℝ) :=
  ∑ e, deriv (boundary p w v e) t

theorem component_ac (b : AbsolutelyContinuousOnInterval (extend v) 0 1)
    (e : SpatialEdge N M) : AbsolutelyContinuousOnInterval (fun x => extend v x e) 0 1 :=
  (ContinuousLinearMap.proj e : RealField N M →L[ℝ] ℍ).lipschitzWith.comp_absolutelyContinuousOnInterval b

theorem charge_apply {t : ℝ} (d : HasDerivAt (extend p) (extend w t) t)
    (b : HasDerivAt (extend w) (extend a t) t)
    (c : HasDerivAt (extend v) (z t) t) :
    charge p w v t = comparison t (extend p t) (extend w t) (extend a t) (extend v t) (z t) := by
  apply sum_congr rfl
  intro e _
  exact (flux_diff (hasDerivAt_pi.mp b e)
    ((hasDerivAt_pi.mp c e).sub (hasDerivAt_pi.mp d e))).deriv

variable (x : Rate p w) (y : Rate w a) (h : Competitor A B v z)

include x y h

theorem boundary_integrable (e : SpatialEdge N M) :
    IntervalIntegrable (deriv (boundary p w v e)) volume 0 1 :=
  (flux_absolute (component_ac y.absolute e)
    ((component_ac h.regular e).sub (component_ac x.absolute e))).intervalIntegrable_deriv

theorem charge_integrable :
    IntervalIntegrable (charge p w v) volume 0 1 := by
  convert IntervalIntegrable.sum univ (fun e _ => boundary_integrable x y h e) using 1
  funext t
  rw [charge,Finset.sum_apply]

theorem charge_zero (f : p 0 = A) (g : p 1 = B) :
    (∫ t in (0:ℝ)..1, charge p w v t) = 0 := by
  unfold charge
  rw [intervalIntegral.integral_finsetSum (fun e _ => boundary_integrable x y h e)]
  apply sum_eq_zero
  intro e _
  refine flux_cancel (component_ac y.absolute e)
    ((component_ac h.regular e).sub (component_ac x.absolute e)) ?_ ?_
  · change extend v ((0:I):ℝ) e - extend p ((0:I):ℝ) e = 0
    rw [extend_val,extend_val,h.first,f,sub_self]
  change extend v ((1:I):ℝ) e - extend p ((1:I):ℝ) e = 0
  rw [extend_val,extend_val,h.last,g,sub_self]

end KSVacuum.Physical.MicroEuler
