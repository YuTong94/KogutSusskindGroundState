import KSVacuum.MicroEulerHamilton
import KSVacuum.AngularLog
import KSVacuum.MicroHeatMetric
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The shortest link geodesic in left exponential coordinates
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open Haar PW.Micro NormedSpace
variable (p q : GroupQ)

def direction (p q : GroupQ) := (1/2:ℝ) • angularLog (reprQ (q*p⁻¹))

theorem direction_im : (direction p q).re = 0 := by
  rw [direction,Quaternion.re_smul,(angularLog_spec (repr_unit _)).1,smul_zero]

theorem direction_norm : ‖direction p q‖ = geodesic p q / 2 := by
  rw [direction,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    (angularLog_spec (repr_unit _)).2.1,geodesic_comm,geodesic_round]
  ring

theorem direction_bound : ‖direction p q‖ ≤ 2*‖reprQ q - reprQ p‖ := by
  rw [direction_norm,geodesic_comm,← Haar.Forest.Rect.dist_repr]
  linarith only [(geodesic_chord q p).2,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le (dist_nonneg (x := q) (y := p))]

theorem direction_exp : exp (direction p q) = reprQ (q*p⁻¹) :=
  (angularLog_spec (repr_unit _)).2.2

def circle (p q : GroupQ) (t : ℝ) := exp (t • direction p q) * reprQ p

def circleSpeed (p q : GroupQ) (t : ℝ) := direction p q * circle p q t

theorem circle_norm (t : ℝ) : ‖circle p q t‖ = 1 := by
  rw [circle,norm_mul,angular_exp_norm (direction_im p q),repr_unit,one_mul]

theorem circle_speed (t : ℝ) : ‖circleSpeed p q t‖ = ‖direction p q‖ := by
  rw [circleSpeed,norm_mul,circle_norm,mul_one]

theorem circle_start : circle p q 0 = reprQ p := by simp [circle]

theorem circle_end : circle p q 1 = reprQ q := by
  rw [circle,one_smul,direction_exp,← map_mul,inv_mul_cancel_right]

theorem circle_deriv (t : ℝ) : HasDerivAt (circle p q) (circleSpeed p q t) t := by
  let := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  have h := (hasDerivAt_exp_smul_const' (direction p q) t).mul_const (reprQ p)
  rw [mul_assoc] at h
  exact h

theorem circle_accel (t : ℝ) :
    HasDerivAt (circleSpeed p q) ((-‖direction p q‖^2) • circle p q t) t := by
  have h := Quaternion.self_mul_star (direction p q)
  rw [Quaternion.star_eq_neg.mpr (direction_im p q),mul_neg,
    Quaternion.normSq_eq_norm_mul_self,← sq ‖direction p q‖] at h
  have y := (circle_deriv p q t).const_mul (direction p q)
  rw [circleSpeed,← mul_assoc,neg_eq_iff_eq_neg.mp h,neg_mul,Quaternion.coe_mul_eq_smul,
    ← neg_smul] at y
  exact y

end KSVacuum.Physical.MicroEuler
