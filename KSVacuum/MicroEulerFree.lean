import KSVacuum.MicroEulerGreatCircle

/-!
# The free boundary problem is solved by linkwise shortest arcs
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

variable (X Y : State N M)

def freePath : RealPath N M :=
  ⟨fun t e => circle (X e) (Y e) t,continuous_pi fun e =>
    (continuous_iff_continuousAt.mpr fun t => (circle_deriv (X e) (Y e) t).continuousAt).comp
      continuous_subtypeVal⟩

def freeSpeed : RealPath N M :=
  ⟨fun t e => circleSpeed (X e) (Y e) t,continuous_pi fun e =>
    (continuous_iff_continuousAt.mpr fun t => (circle_accel (X e) (Y e) t).continuousAt).comp
      continuous_subtypeVal⟩

theorem free_rate : Rate (freePath X Y) (freeSpeed X Y) := by
  intro t
  have d : HasDerivAt (fun x : ℝ => fun e => circle (X e) (Y e) x) (freeSpeed X Y t) t :=
    hasDerivAt_pi.mpr fun _ => circle_deriv ..
  exact d.hasDerivWithinAt.congr_of_mem (fun x hx => by
    rw [extend,Set.projIcc_of_mem zero_le_one hx]; rfl) t.2

theorem free_equation : Rate (freeSpeed X Y) (realForce 0 (freePath X Y) (freeSpeed X Y)) := by
  intro t
  have d : HasDerivAt (fun x : ℝ => fun e => circleSpeed (X e) (Y e) x)
      (realForce 0 (freePath X Y) (freeSpeed X Y) t) t := by
    apply hasDerivAt_pi.mpr
    intro e
    rw [realForce_apply,ambient,radial,real_inner_self_eq_norm_sq]
    have a : incident 0 (freePath X Y t) e = 0 := by simp [incident]
    rw [a,sub_zero,inner_zero_left,zero_sub]
    exact (circle_accel (X e) (Y e) t).congr_deriv (by rw [← circle_speed _ _ t]; rfl)
  exact d.hasDerivWithinAt.congr_of_mem (fun x hx => by
    rw [extend,Set.projIcc_of_mem zero_le_one hx]; rfl) t.2

theorem free_solves :
    Solves (actual X) (actual Y) (realForce 0) (freePath X Y) (freeSpeed X Y) :=
  ⟨funext (fun _ => circle_start ..),funext (fun _ => circle_end ..),
    free_rate X Y,free_equation X Y⟩

theorem free_bound_speed :
    ‖freeSpeed X Y‖ ≤ 2*‖actual Y-actual X‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro e
  change ‖circleSpeed (X e) (Y e) t‖ ≤ _
  rw [circle_speed]
  exact (direction_bound ..).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (actual Y-actual X) e) zero_le_two)

end KSVacuum.Physical.MicroEuler
