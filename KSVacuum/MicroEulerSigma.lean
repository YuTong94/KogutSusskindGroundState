import KSVacuum.MicroEulerFree

/-!
# Identification of the free classical action with the sum of squared distances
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

def sigma (X Y : State N M) := 1/2 * ∑ e, geodesic (X e) (Y e)^2

theorem free_mass (X Y : State N M) (t : I) :
    2 * mass (freeSpeed X Y t) = sigma X Y := by
  rw [mass,sigma,mul_sum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  change 2 * ‖circleSpeed (X e) (Y e) t‖^2 = _
  rw [circle_speed,direction_norm]
  ring

variable {A B : RealField N M} {p w : RealPath N M} {ν : Charges N M}

theorem lift_path_norm (w : RealPath N M) : ‖post liftField w‖ ≤ ‖embedL‖*‖w‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
    (lift_norm (w t)).trans (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) (norm_nonneg embedL))

theorem Near.only (h : Near r A B ν) (b : Solves A B (realForce ν) p w)
    (v : ‖post liftField w‖ ≤ r) :
    trajectory r A B ν = p ∧ tangent r A B ν = w := by
  have j := (restrict_force ν).solution b
  have a : Inside (update (liftField A) (liftField B) (force (weights ν))) r :=
    inside_force h.small h.domain.2.2.le h.domain.1.le h.domain.2.1.le
  obtain ⟨q,e⟩ := selected_unique a j v
  unfold trajectory tangent orbit motion physicalInput
  dsimp only
  rw [← q,← e]
  exact ⟨rfl,rfl⟩

theorem Near.free_arc (h : Near r (actual X) (actual Y) ν) :
    trajectory r (actual X) (actual Y) 0 = freePath X Y ∧
    tangent r (actual X) (actual Y) 0 = freeSpeed X Y := by
  refine h.free.only (free_solves X Y) ((lift_path_norm _).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (free_bound_speed X Y) (norm_nonneg embedL),
    h.close,h.small.pos]

theorem Near.free_cost (h : Near r (actual X) (actual Y) ν) (u : Short r) :
    cost r 0 (actual X) (actual Y) = sigma X Y := by
  have b : Near r (actual X) (actual Y) (uniform N M 0) := h.free
  have k := b.cost_identity u le_rfl
  have e : uniform N M 0 = 0 := rfl
  rw [e,h.free_arc.2,free_mass] at k
  simpa only [mul_zero,zero_mul,add_zero,sub_zero] using k

end KSVacuum.Physical.MicroEuler
