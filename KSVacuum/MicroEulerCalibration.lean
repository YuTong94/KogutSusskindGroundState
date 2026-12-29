import KSVacuum.MicroEulerHessian

/-!
# Pointwise action comparison with an exact endpoint term
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace

def flux (t : ℝ) (w d : ℍ) : ℝ :=
  4*⟪w,d⟫ - 2*(t-1/2)*⟪d,d⟫

def fluxRate (t : ℝ) (w d a b : ℍ) : ℝ :=
  4*(⟪w,b⟫+⟪a,d⟫) - (2*⟪d,d⟫ + 2*(t-1/2)*(⟪d,b⟫+⟪b,d⟫))

theorem normal_chord {u v : ℍ} (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    2*⟪u,v-u⟫ = -‖v-u‖^2 := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    real_inner_comm u v,a,b]
  ring

theorem cross_estimate (t : I) (b d : ℍ) :
    -(‖b‖^2+‖d‖^2) ≤ 2*((t:ℝ)-1/2)*(⟪d,b⟫+⟪b,d⟫) := by
  have y : |2*((t:ℝ)-1/2)| ≤ 1 := abs_le.mpr
    ⟨by linarith [t.2.1],by linarith [t.2.2]⟩
  apply (abs_le.mp (show |2*((t:ℝ)-1/2)*(⟪d,b⟫+⟪b,d⟫)| ≤ ‖b‖^2 + ‖d‖^2 from ?_)).1
  rw [abs_mul,real_inner_comm d b,← two_mul,abs_mul 2 ⟪d,b⟫,show |(2:ℝ)| = 2 by norm_num]
  exact (mul_le_mul y (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm d b)
    zero_le_two) (by positivity) zero_le_one).trans (show
      1 * (2 * (‖d‖ * ‖b‖)) ≤ ‖b‖^2 + ‖d‖^2 by linarith [sq_nonneg (‖d‖-‖b‖)])

theorem velocity_identity (w z : ℍ) :
    2*(‖z‖^2 - ‖w‖^2) = 4*⟪w,z-w⟫ + 2*‖z-w‖^2 := by
  rw [norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm w z]
  ring

theorem edge_support {u v : ℍ} (a : ‖u‖ = 1) (b : ‖v‖ = 1)
    {l : ℝ} (c : |l| ≤ 1/8) (w z F : ℍ) (t : I) :
    fluxRate t w (v-u) (l • u - F) (z-w) + ‖z-w‖^2 + (3/4)*‖v-u‖^2 ≤
      2*‖z‖^2 - 2*‖w‖^2 - 4*⟪F,v-u⟫ := by
  rw [fluxRate,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  linarith only [velocity_identity w z,cross_estimate t (z-w) (v-u),
    congrArg (l * ·) (normal_chord a b),
    mul_le_mul_of_nonneg_right (abs_le.mp c).1 (sq_nonneg ‖v-u‖)]

end KSVacuum.Physical.MicroEuler
