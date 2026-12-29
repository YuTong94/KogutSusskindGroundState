import KSVacuum.MicroEulerFreeDerivative

/-!
# Velocity and position errors with a uniform plaquette weight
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

def magneticConstant : ℝ := ‖projectQ‖ * (4 * magneticPrice outer)

theorem magneticConstant_nonneg : 0 ≤ magneticConstant :=
  mul_nonneg (norm_nonneg projectQ) (mul_nonneg (by norm_num) magneticPrice_nonneg)

theorem square_weight (N M : ℕ) [NeZero N] [NeZero M] (s : ℝ) :
    ‖uniform N M (s^2)‖ ≤ s^2 := by
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr
  intro x
  rw [uniform,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

variable (h : Near r (actual X) (actual Y) (uniform N M (s^2)))
include h

theorem Near.speed_difference :
    ‖tangent r (actual X) (actual Y) (uniform N M (s^2)) - freeSpeed X Y‖ ≤
      magneticConstant * s^2 := by
  rw [← h.free_arc.2,magneticConstant,mul_assoc,mul_assoc]
  exact h.velocity_error.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (square_weight N M s)
      magneticPrice_nonneg) (by norm_num)) (norm_nonneg projectQ))

theorem Near.terminal_difference (e : SpatialEdge N M) :
    ‖terminalSpeed r s X Y e - freeSpeed X Y 1 e‖ ≤ magneticConstant * s^2 := by
  let w := tangent r (actual X) (actual Y) (uniform N M (s^2)) - freeSpeed X Y
  exact (norm_le_pi_norm (w 1) e).trans ((w.norm_coe_le_norm 1).trans h.speed_difference)

theorem Near.position_difference (t : I) :
    ‖trajectory r (actual X) (actual Y) (uniform N M (s^2)) t - freePath X Y t‖ ≤
      2 * (magneticConstant * s^2) * (t:ℝ) * (1-t) := by
  have d := h.solves
  have k := free_solves X Y
  refine (d.path.compare k.path (d.first.trans k.first.symm) (d.last.trans k.last.symm) t).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.speed_difference zero_le_two) t.2.1) (sub_nonneg.mpr t.2.2)

end KSVacuum.Physical.MicroEuler
