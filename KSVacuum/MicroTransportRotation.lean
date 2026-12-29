import KSVacuum.MicroTransportAngular
import KSVacuum.MicroTransportPhysical
import KSVacuum.MicroBarrierTransport

/-!
# Restriction of the complex angular derivative to a real rotation
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}

omit [NeZero N] [NeZero M] in
theorem basisC_state (X Y : State N M) (s : ℝ) (e : SpatialEdge N M) (i : Fin 3) :
    basisC e i (stateData X Y s) = (0,liftField (basisAt Y e i),0) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  by_cases a : j = e
  · subst j
    change (if e = e then axisC i (liftField (actual Y) e) else 0) = _
    rw [ite_eq_left (show e = e from rfl),axisC,liftField_apply]
    change _ = liftField (basisAt Y e i) e
    rw [liftField_apply,basisAt,ite_eq_left (show e = e from rfl),map_mul]
  change (if j = e then _ else 0) = liftField (basisAt Y e i) j
  rw [ite_eq_right a,liftField_apply,basisAt,ite_eq_right a,map_zero]

theorem state_turn_deriv (X Y : State N M) (s : ℝ) (e : SpatialEdge N M) (i : Fin 3) :
    HasDerivAt (fun t => stateData X (turnAt e i t Y) s) (basisC e i (stateData X Y s)) 0 := by
  rw [basisC_state]
  have d := liftField.hasFDerivAt.comp_hasDerivAt 0 (vary_deriv Y e i)
  exact (hasDerivAt_const 0 (liftField (actual X))).prodMk
    (d.prodMk (hasDerivAt_const 0 (weights (uniform N M (s^2)))))

theorem angularC_deriv (q : ContDiffAt ℂ ∞ f (stateData X Y s))
    (e : SpatialEdge N M) (i : Fin 3) :
    HasDerivAt (fun t => f (stateData X (turnAt e i t Y) s))
      (angularC e i f (stateData X Y s)) 0 := by
  have b := (q.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  exact b.comp_hasDerivAt_of_eq 0 (state_turn_deriv X Y s e i)
    (by rw [Barrier.turnAt_zero])

theorem angularC_re (q : ContDiffAt ℂ ∞ f (stateData X Y s))
    (e : SpatialEdge N M) (i : Fin 3) :
    angular e i (fun B => (f (stateData X B s)).re) Y =
      (angularC e i f (stateData X Y s)).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (angularC_deriv q e i)).deriv

theorem RealSource.angular (q : RealSource r f) (e : SpatialEdge N M) (i : Fin 3) :
    RealSource r (angularC e i f) := by
  intro s X Y h
  refine ⟨angularC_smooth (q h).1 e i,?_⟩
  have d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (angularC_deriv (q h).1 e i)
  exact d.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    ((h.turn e i).mono fun _ j => (q j).2))

end KSVacuum.Physical.MicroEuler
