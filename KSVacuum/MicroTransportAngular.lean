import KSVacuum.MicroTransportIntegrand
import KSVacuum.MicroTransportAxes

/-!
# Complex angular vector fields and terminal momenta
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {r : ℝ} {x : Input N M}
open Finset Haar
variable {f g : Source N M}

def axisC (i : Fin 3) (q : Biquat) := includeQ (Atlas.gen i) * q

def basisC (e : SpatialEdge N M) (i : Fin 3) (x : Input N M) : Input N M :=
  (0,(fun j => if j = e then axisC i (x.2.1 e) else 0),0)

def angularC (e : SpatialEdge N M) (i : Fin 3) (f : Source N M) : Source N M :=
  fun x => fderiv ℂ f x (basisC e i x)

def momentumC (r : ℝ) (e : SpatialEdge N M) (i : Fin 3) : Source N M :=
  fun x => 4 * bilinear (motion r x 1 e) (axisC i (x.2.1 e))

def lapC (f : Source N M) : Source N M :=
  fun x => ∑ e, ∑ i, angularC e i (angularC e i f) x

def pairC (f g : Source N M) : Source N M :=
  fun x => ∑ e, ∑ i, angularC e i f x * angularC e i g x

theorem basisC_smooth (e : SpatialEdge N M) (i : Fin 3) : ContDiff ℂ ∞ (basisC e i) := by
  apply ContDiff.prodMk contDiff_const
  apply ContDiff.prodMk _ contDiff_const
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = e
  · simp only [ite_eq_left h,axisC]
    fun_prop
  simp only [ite_eq_right h]
  exact contDiff_const

theorem angularC_smooth (d : ContDiffAt ℂ ∞ f x) (e : SpatialEdge N M) (i : Fin 3) :
    ContDiffAt ℂ ∞ (angularC e i f) x :=
  (d.fderiv_right (by simp)).clm_apply (basisC_smooth e i).contDiffAt

theorem momentumC_smooth (u : Small r) (h : x ∈ admissibleSet N M r)
    (e : SpatialEdge N M) (i : Fin 3) : ContDiffAt ℂ ∞ (momentumC r e i) x := by
  have a : ContDiffAt ℂ ∞ (fun z => motion r z 1 e) x :=
    ((ContinuousLinearMap.proj e : Field N M →L[ℂ] Biquat).contDiff.contDiffAt.comp x
      ((ContinuousMap.evalCLM ℂ (1:I) (M := Field N M)).contDiff.contDiffAt.comp x
        ((motion_smooth u h).of_le le_top)))
  unfold momentumC bilinear axisC
  apply ContDiffAt.mul contDiffAt_const
  apply realQ.contDiff.contDiffAt.comp x
  apply a.mul
  apply flipQ.contDiff.contDiffAt.comp x
  fun_prop

theorem lapC_smooth (d : ContDiffAt ℂ ∞ f x) : ContDiffAt ℂ ∞ (lapC f) x :=
  ContDiffAt.sum fun e _ => ContDiffAt.sum fun i _ =>
    angularC_smooth (angularC_smooth d e i) e i

theorem pairC_smooth (a : ContDiffAt ℂ ∞ f x) (b : ContDiffAt ℂ ∞ g x) :
    ContDiffAt ℂ ∞ (pairC f g) x :=
  ContDiffAt.sum fun e _ => ContDiffAt.sum fun i _ =>
    (angularC_smooth a e i).mul (angularC_smooth b e i)

end KSVacuum.Physical.MicroEuler
