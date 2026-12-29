import KSVacuum.MicroHeatDual
import KSVacuum.MicroHeatOdd

/-!
# The odd periodic Gaussian representation with physical time and angle
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def reducedTime (t : ℝ) := t / (8*π)

def reducedAngle (θ : ℝ) := θ / (2*π)

def amplitude (t : ℝ) := 2 * exp (t/8) / (t * √(reducedTime t))

theorem reducedTime_pos {t : ℝ} (ht : 0 < t) : 0 < reducedTime t := by
  unfold reducedTime
  positivity

theorem amplitude_pos {t : ℝ} (ht : 0 < t) : 0 < amplitude t := by
  have := reducedTime_pos ht
  unfold amplitude
  positivity

theorem damp_split (t : ℝ) (n : ℕ) :
    damping t n = exp (t/8) * exp (-π*reducedTime t*(n+1:ℝ)^2) := by
  rw [damping,← exp_add,Test.weight,reducedTime]
  congr 1
  field_simp
  ring

theorem radial_sine {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    4*π * (sin θ * radialKernel t θ) =
      exp (t/8) * (jacobiTheta₂' (-(reducedAngle θ:ℂ)) (imaginaryTime (reducedTime t))).re := by
  rw [theta_sine (reducedTime_pos ht),radialKernel,← tsum_mul_left,← tsum_mul_left,
    ← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : 2*π*(n+1:ℝ)*reducedAngle θ = (n+1:ℝ)*θ := by
    unfold reducedAngle
    field_simp
  rw [e,radialTerm,damp_split,← angular_sin]
  ring

theorem image_term {t : ℝ} (ht : 0 < t) (θ : ℝ) (n : ℤ) :
    (reducedTime t * √(reducedTime t)) *
      (2*π / (reducedTime t * √(reducedTime t)) * (reducedAngle θ+n:ℝ) *
        exp (-π/reducedTime t * (reducedAngle θ+n:ℝ)^2)) =
      imageTerm t θ n := by
  have e : -π/reducedTime t * (reducedAngle θ+n:ℝ)^2 = -2*(θ+2*π*n)^2/t := by
    unfold reducedTime reducedAngle
    field_simp
    ring
  have a := reducedTime_pos ht
  rw [e,imageTerm,oddGaussian]
  unfold reducedAngle
  field_simp

theorem image_hasSum {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    HasSum (imageTerm t θ)
      ((reducedTime t * √(reducedTime t)) *
        (jacobiTheta₂' (-(reducedAngle θ:ℂ)) (imaginaryTime (reducedTime t))).re) :=
  ((theta_dual (reducedTime_pos ht) (reducedAngle θ)).mul_left
    (reducedTime t * √(reducedTime t))).congr_fun (fun n => (image_term ht θ n).symm)

theorem image_identity {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    sin θ * radialKernel t θ = amplitude t * ∑' n, imageTerm t θ n := by
  apply mul_left_cancel₀ (by positivity : 4*π ≠ 0)
  rw [radial_sine ht,(image_hasSum ht θ).tsum_eq,amplitude]
  have a := reducedTime_pos ht
  have e : 8*π*reducedTime t = t := by unfold reducedTime; field_simp
  let d := (jacobiTheta₂' (-(reducedAngle θ:ℂ)) (imaginaryTime (reducedTime t))).re
  calc
    _ = (8*π*reducedTime t/t) * (exp (t/8)*d) := by rw [e,div_self ht.ne',one_mul]
    _ = _ := by
      unfold d
      field_simp
      ring

end KSVacuum.Physical.PW.Micro
