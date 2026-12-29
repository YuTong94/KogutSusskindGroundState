import KSVacuum.MicroEulerInterior

/-!
# The minimizing characteristic through a pair of group fields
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

def asState (A : RealField N M) : State N M :=
  fun e => if h : ‖A e‖ = 1 then Haar.unit (A e) h else 1

omit [NeZero N] [NeZero M] in
theorem actual_asState {A : RealField N M} (h : ∀ e, ‖A e‖ = 1) :
    actual (asState A) = A := by
  funext e
  simp only [actual,Function.comp_apply,asState,dite_eq_left (h e)]
  rfl

omit [NeZero N] [NeZero M] in
theorem actual_injective : Function.Injective (@actual N M) := by
  intro X Y e
  exact funext (fun i => Subtype.ext (congrFun e i))

def travel (r s : ℝ) (X Y : State N M) (a : I) :=
  asState (trajectory r (actual X) (actual Y) (uniform N M (s^2)) a)

omit [NeZero N] [NeZero M] in
theorem square_scale (a : I) : ((a:ℝ)^2 • uniform N M (s^2)) = uniform N M ((s*a)^2) := by
  funext i
  simp only [Pi.smul_apply,uniform,smul_eq_mul,mul_pow,mul_comm]

variable (h : Interior r (actual X) (actual Y) (uniform N M (s^2)))
include h

theorem Interior.position (a : I) : actual (travel r s X Y a) = trajectory r (actual X) (actual Y) (uniform N M (s^2)) a :=
  actual_asState (A := trajectory r (actual X) (actual Y) (uniform N M (s^2)) a)
    (h.toNear.sphere h.short a)

theorem Interior.start : travel r s X Y 0 = X := by
  apply actual_injective
  rw [h.position,h.toNear.solves.first]

theorem Interior.finish : travel r s X Y 1 = Y := by
  apply actual_injective
  rw [h.position,h.toNear.solves.last]

theorem Interior.travel_interior (a : I) :
    Interior r (actual X) (actual (travel r s X Y a)) (uniform N M ((s*a)^2)) := by
  rw [h.position,← square_scale]
  exact h.along a

theorem Interior.compose (a b : I) :
    travel r (s*a) X (travel r s X Y a) b = travel r s X Y (a*b) := by
  apply actual_injective
  rw [(h.travel_interior a).position,h.position,h.position,← square_scale,
    (h.toNear.subpath a (h.near_along a)).1,segment_apply]

theorem Interior.terminal (a : I) :
    terminalSpeed r (s*a) X (travel r s X Y a) = (a:ℝ) • tangent r (actual X) (actual Y) (uniform N M (s^2)) a := by
  rw [terminalSpeed,h.position,← square_scale,(h.toNear.subpath a (h.near_along a)).2,
    _root_.smul_apply,segment_apply,mul_one]

end KSVacuum.Physical.MicroEuler
