import KSVacuum.MicroTransportPhysical
import KSVacuum.MicroTransportAngular

/-!
# The complex terminal covector agrees with the real first variation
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

theorem momentumC_state (h : Near r (actual X) (actual Y) (uniform N M (s^2)))
    (e : SpatialEdge N M) (i : Fin 3) :
    momentumC r e i (stateData X Y s) =
      ((4*⟪terminalSpeed r s X Y e,Atlas.gen i * actual Y e⟫:ℝ):ℂ) := by
  rw [momentumC,stateData,← h.lift_speed,post_apply,liftField_apply]
  change 4 * bilinear (includeQ (terminalSpeed r s X Y e))
    (axisC i (liftField (actual Y) e)) = _
  rw [axisC,liftField_apply,← map_mul,bilinear_real,Complex.ofReal_mul]
  norm_num

theorem momentumC_real (r : ℝ) (e : SpatialEdge N M) (i : Fin 3) :
    RealSource r (momentumC r e i) := by
  intro s X Y h
  refine ⟨momentumC_smooth h.small h.toNear.domain _ _,?_⟩
  rw [momentumC_state h.toNear,Complex.ofReal_im]

theorem momentumC_free (h : Near r (actual X) (actual Y) 0) (u : Short r)
    (e : SpatialEdge N M) (i : Fin 3) :
    momentumC r e i (stateData X Y 0) = (angular e i (sigma X) Y : ℂ) := by
  have a : uniform N M (0^2) = 0 := by simp [uniform,funext_iff]
  have v : Near r (actual X) (actual Y) (uniform N M (0^2)) := by rwa [a]
  rw [momentumC_state (s := 0) v,terminalSpeed,a,h.free_arc.2,h.sigma_angular u]

end KSVacuum.Physical.MicroEuler
