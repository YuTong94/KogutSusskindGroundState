import KSVacuum.MicroEulerSigma
import KSVacuum.MicroEulerHomogeneous

/-!
# Uniqueness and restriction of the selected trajectory
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

variable {ν : Charges N M} (h : Near r A B ν)
include h

theorem Near.lift_speed : post liftField (tangent r A B ν) =
    motion r (physicalInput A B ν) := by
  have a : Inside (update (liftField A) (liftField B) (force (weights ν))) r :=
    inside_force h.small h.domain.2.2.le h.domain.1.le h.domain.2.1.le
  obtain ⟨q,k⟩ := (restrict_force ν).speed_mem (A := A) (B := B)
    (lift_range_closed (N := N) (M := M)) a
  change post liftField q = motion r (physicalInput A B ν) at k
  have b : post dropField (post liftField q) = q :=
    ContinuousMap.ext fun _ => drop_lift _
  rw [tangent,← k,b]

theorem Near.scaled_speed (a : I) :
    ‖post liftField ((a:ℝ) • segment a (tangent r A B ν))‖ ≤ r := by
  have k : post liftField (segment a (tangent r A B ν)) =
      segment a (post liftField (tangent r A B ν)) := rfl
  rw [map_smul,k,h.lift_speed]
  exact (segment_scaled_bound a _).trans (motion_bound h.small h.domain).le

theorem Near.subpath (a : I)
    (b : Near r A (trajectory r A B ν a) ((a:ℝ)^2 • ν)) :
    trajectory r A (trajectory r A B ν a) ((a:ℝ)^2 • ν) = segment a (trajectory r A B ν) ∧
    tangent r A (trajectory r A B ν a) ((a:ℝ)^2 • ν) =
      (a:ℝ) • segment a (tangent r A B ν) :=
  b.only (h.solves.segment_solves a) (h.scaled_speed a)

end KSVacuum.Physical.MicroEuler
