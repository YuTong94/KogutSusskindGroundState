import KSVacuum.MicroEulerGreen

/-!
# Recovering the two endpoints and the velocity equation from a continuous acceleration
-/

noncomputable section
open MeasureTheory Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (A B : E) (f w : C(I,E))

def velocity := constantL ℝ (B-A) + correction f

def position := constantL ℝ A + primitive w

theorem primitive_add (g : C(I,E)) :
    primitive (f+g) = primitive f + primitive g := map_add (integralL ℝ) f g

theorem start : position A w 0 = A := by
  rw [position,_root_.add_apply,constantL_apply,primitive_zero,add_zero]

theorem finish : position A (velocity A B f) 1 = B := by
  rw [position,velocity,primitive_add,_root_.add_apply,constantL_apply,
    _root_.add_apply,primitive_constant,correction_mean,show ((1:I):ℝ) = 1 by rfl,one_smul]
  abel

theorem velocity_norm : ‖velocity A B f‖ ≤ ‖B-A‖ + 2*‖f‖ := by
  refine (norm_add_le ..).trans (add_le_add ?_ (correction_norm f))
  exact (constant_norm ..).le

theorem velocity_sub (g : C(I,E)) :
    ‖velocity A B f - velocity A B g‖ ≤ 2 * ‖f-g‖ := by
  rw [velocity,velocity,add_sub_add_left_eq_sub]
  exact correction_change f g

theorem position_sub (g : C(I,E)) : ‖position A w - position A g‖ ≤ ‖w-g‖ := by
  rw [position,position,add_sub_add_left_eq_sub,← primitive_sub]
  exact primitive_norm _

theorem position_close (t : I) : ‖position A w t - A‖ ≤ ‖w‖ * (t:ℝ) := by
  rw [position,_root_.add_apply,constantL_apply,add_sub_cancel_left]
  exact primitive_bound w t

end KSVacuum.Physical.MicroEuler
