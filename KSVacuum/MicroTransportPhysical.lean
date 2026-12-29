import KSVacuum.MicroTransportSolution
import KSVacuum.MicroEulerTravel

/-!
# Real spacetime points inside the complex transport domain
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

def stateData (X Y : State N M) (s : ℝ) :=
  physicalInput (actual X) (actual Y) (uniform N M (s^2))

abbrev Tube (r s : ℝ) (X Y : State N M) :=
  Interior r (actual X) (actual Y) (uniform N M (s^2))

def RealSource (r : ℝ) (f : Source N M) : Prop :=
  ∀ ⦃s : ℝ⦄ ⦃X Y : State N M⦄, Tube r s X Y →
    ContDiffAt ℂ ∞ f (stateData X Y s) ∧ (f (stateData X Y s)).im = 0

omit [NeZero N] [NeZero M] in
theorem stateData_diag (X : State N M) :
    stateData X X 0 = (liftField (actual X),liftField (actual X),0) := by
  simp [stateData,physicalInput,weights,uniform,funext_iff]

variable (h : Tube r s X Y)
include h

theorem Interior.data_track (a : I) :
    track r (stateData X Y s) a = stateData X (travel r s X Y a) (s*a) := by
  rw [stateData,h.toNear.lift_track,stateData,h.position,square_scale]

theorem RealSource.along (q : RealSource r f) (a : I) :
    ContDiffAt ℂ ∞ f (track r (stateData X Y s) a) := by
  rw [h.data_track]
  exact (q (h.travel_interior a)).1

theorem RealSource.along_real (q : RealSource r f) (a : I) :
    (f (track r (stateData X Y s) a)).im = 0 := by
  rw [h.data_track]
  exact (q (h.travel_interior a)).2

omit h in
theorem Interior.eventual {U : ℝ → RealField N M} {A B : RealField N M}
    (p : Interior r A (U 0) (uniform N M (s^2))) (v : HasDerivAt U B 0)
    (w : ∀ᶠ t in 𝓝 0, ∀ e, ‖U t e‖ = 1) :
    ∀ᶠ t in 𝓝 0, Interior r A (U t) (uniform N M (s^2)) := by
  have b := Near.eventually (b := fun _ => s^2) p.toNear v (hasDerivAt_const 0 (s^2)) w
  have c : ContinuousAt (fun t => ‖embedL‖ * ‖speedAt r A (U t,s^2)‖) 0 :=
    continuousAt_const.mul (p.toNear.speed_smooth.continuousAt.comp
      (f := fun t => (U t,s^2)) (v.continuousAt.prodMk continuousAt_const)).norm
  have j : ‖embedL‖ * ‖speedAt r A (U 0,s^2)‖ < r/4 := p.slow
  filter_upwards [b,c.eventually (gt_mem_nhds j)] with t a l
  exact ⟨a,p.short,l⟩

theorem Interior.turn (e : SpatialEdge N M) (i : Fin 3) :
    ∀ᶠ t in 𝓝 (0:ℝ), Tube r s X (turnAt e i t Y) := by
  have a : Interior r (actual X) (vary Y e i 0) (uniform N M (s^2)) := by
    rw [vary_zero]
    exact h
  exact a.eventual (vary_deriv Y e i) (Eventually.of_forall fun _ => actual_unit _)

end KSVacuum.Physical.MicroEuler
