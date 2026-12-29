import KSVacuum.MicroEulerRestriction
import KSVacuum.MicroEulerAmbient
import KSVacuum.MicroEulerSolution

/-!
# The real magnetic solution is the restriction of the analytic branch
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]

def physicalInput (A B : RealField N M) (s : Charges N M) : Input N M :=
  (liftField A,liftField B,weights s)

def trajectory (r : ℝ) (A B : RealField N M) (s : Charges N M) :=
  post dropField (orbit r (physicalInput A B s))

def tangent (r : ℝ) (A B : RealField N M) (s : Charges N M) :=
  post dropField (motion r (physicalInput A B s))

theorem restrict_force (s : Charges N M) :
    Intertwines liftField (realForce s) (force (weights s)) := lift_realForce s

variable {A B : RealField N M} {s : Charges N M} {r : ℝ}

theorem weights_norm (s : Charges N M) : ‖weights s‖ = ‖s‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro x
    rw [weights,Complex.norm_real]
    exact norm_le_pi_norm ..
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro x
  simpa only [weights,Complex.norm_real] using norm_le_pi_norm (weights s) x

structure Near (r : ℝ) (A B : RealField N M) (s : Charges N M) : Prop where
  small : Small r
  first : ∀ e, ‖A e‖ = 1
  last : ∀ e, ‖B e‖ = 1
  close : ‖embedL‖ * ‖B-A‖ < r/4
  weight : ‖s‖ < r^2

variable (h : Near r A B s)
include h

theorem Near.unit : ‖A‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun e => (h.first e).le

theorem Near.domain : physicalInput A B s ∈ admissibleSet N M r := by
  refine ⟨(lift_norm A).trans_lt ?_,?_,?_⟩
  · unfold outer
    linarith only [mul_le_mul_of_nonneg_left h.unit (norm_nonneg embedL)]
  · change ‖liftField B - liftField A‖ < _
    rw [← map_sub]
    exact (lift_norm _).trans_lt h.close
  change ‖weights s‖ < _
  rw [weights_norm]
  exact h.weight

theorem Near.solves :
    Solves A B (realForce s) (trajectory r A B s) (tangent r A B s) := by
  have a : Inside (update (liftField A) (liftField B) (force (weights s))) r :=
    inside_force h.small h.domain.2.2.le h.domain.1.le h.domain.2.1.le
  unfold trajectory tangent orbit motion physicalInput
  dsimp only
  exact (restrict_force s).real_solution (A := A) (B := B) (g := dropField)
    (lift_range_closed (N := N) (M := M)) a (fun x => drop_lift x)

theorem Near.speed : ‖tangent r A B s‖ ≤ ‖projectQ‖*r :=
  (path_drop _).trans (mul_le_mul_of_nonneg_left (motion_bound h.small h.domain).le
    (norm_nonneg projectQ))

end KSVacuum.Physical.MicroEuler
