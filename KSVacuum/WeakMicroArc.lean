import KSVacuum.WeakGaussianCoordinates
import KSVacuum.EllipticODE

/-!
# Exact cost of one oscillator mode including zero frequency
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Axis LinearMap

open Uneven.Slab.Elliptic

def arc (w a b t : ℝ) := bridge (1-t) w * a + bridge t w * b

def speed (w a b t : ℝ) := -jet (1-t) w * a + jet t w * b

def powerMode (w a b t : ℝ) := (speed w a b t)^2 + w^2 * (arc w a b t)^2

variable (w a b t : ℝ)

theorem arc_zero : arc w a b 0 = a := by simp [arc,bridge_zero,bridge_one]

theorem arc_one : arc w a b 1 = b := by simp [arc,bridge_zero,bridge_one]

theorem arc_rate : HasDerivAt (arc w a b) (speed w a b t) t := by
  have d := ((bridge_deriv w (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)).mul_const a
  exact (d.add ((bridge_deriv w t).mul_const b)).congr_deriv (by unfold speed; ring)

theorem speed_rate : HasDerivAt (speed w a b) (w^2 * arc w a b t) t := by
  have d := ((jet_deriv w (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)).neg.mul_const a
  exact (d.add ((jet_deriv w t).mul_const b)).congr_deriv (by unfold arc; ring)

theorem powerMode_cont : Continuous (powerMode w a b) := by
  have s : Continuous (speed w a b) := continuous_iff_continuousAt.mpr fun u =>
    (speed_rate w a b u).continuousAt
  have h : Continuous (arc w a b) := continuous_iff_continuousAt.mpr fun u =>
    (arc_rate w a b u).continuousAt
  exact (s.pow 2).add (continuous_const.mul (h.pow 2))

theorem powerMode_integral :
    (∫ t in (0:ℝ)..1, powerMode w a b t) =
      (cosh w * (a^2+b^2)-2*a*b) / Mesh.ratio w := by
  have k (s : ℝ) : HasDerivAt (fun t => arc w a b t * speed w a b t)
      (powerMode w a b s) s :=
    ((arc_rate w a b s).mul (speed_rate w a b s)).congr_deriv (by unfold powerMode; ring)
  have e : damp w = (Mesh.ratio w)⁻¹ := by
    by_cases h : w = 0 <;> simp [damp,Mesh.ratio,h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => k t)
    ((powerMode_cont w a b).intervalIntegrable _ _),arc_zero,arc_one]
  simp only [speed,sub_zero,sub_self,jet,e,zero_mul,one_mul,cosh_zero,div_eq_mul_inv]
  ring

end KSVacuum.Weak.Gaussian.Micro
