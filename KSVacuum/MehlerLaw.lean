import KSVacuum.MehlerScalar
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Normalized one-dimensional Mehler kernel and exact composition

The width c is fixed while the dimensionless time changes. All
normalization factors are kept when gluing two intervals.
-/

noncomputable section
open MeasureTheory Real Finset Filter
namespace KSVacuum.Oscillator.Mehler
variable {s t c u : ℝ}

def width (c t : ℝ) := c / (2 * sinh t)

def cost (c t x y : ℝ) := width c t * (cosh t * (x^2+y^2) - 2*x*y)

def kernel (c t x y : ℝ) := √(width c t / π) * exp (-cost c t x y)

theorem width_pos (hc : 0 < c) (ht : 0 < t) : 0 < width c t :=
  div_pos hc (mul_pos (by norm_num) (sinh_pos_iff.mpr ht))

theorem kernel_pos (hc : 0 < c) (ht : 0 < t) (x y : ℝ) : 0 < kernel c t x y :=
  mul_pos (sqrt_pos.mpr (div_pos (width_pos hc ht) pi_pos)) (exp_pos _)

def center (s t x y : ℝ) := (sinh t*x + sinh s*y)/sinh (s+t)

def middle (c s t : ℝ) := c*sinh (s+t)/(2*sinh s*sinh t)

theorem complete (hs : 0 < s) (ht : 0 < t) (c x y z : ℝ) :
    cost c s x z + cost c t z y =
      cost c (s+t) x y + middle c s t * (z-center s t x y)^2 := by
  have a := sinh_pos_iff.mpr hs
  have b := sinh_pos_iff.mpr ht
  have d := sinh_pos_iff.mpr (add_pos hs ht)
  have k := sinh_sub (s+t) s
  have l := sinh_sub (s+t) t
  rw [add_sub_cancel_left] at k
  rw [add_sub_cancel_right] at l
  unfold cost width middle center
  field_simp
  linear_combination -c*x^2*sinh t*k - c*y^2*sinh s*l -
    c*z^2*sinh (s+t)*sinh_add s t

theorem factor (hc : 0 < c) (hs : 0 < s) (ht : 0 < t) :
    √(width c s/π) * √(width c t/π) * √(π/middle c s t) = √(width c (s+t)/π) := by
  have a := sinh_pos_iff.mpr hs
  have b := sinh_pos_iff.mpr ht
  have d := sinh_pos_iff.mpr (add_pos hs ht)
  unfold width middle
  rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
  congr 1
  field_simp

theorem compose (hc : 0 < c) (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (∫ z : ℝ, kernel c s x z * kernel c t z y) = kernel c (s+t) x y := by
  have k (z : ℝ) : kernel c s x z * kernel c t z y =
      √(width c s/π) * √(width c t/π) * exp (-cost c (s+t) x y) *
      exp (-middle c s t * (z-center s t x y)^2) := by
    rw [kernel,kernel,mul_mul_mul_comm,← exp_add,← neg_add,complete hs ht,neg_add,
      exp_add,neg_mul]
    ring
  simp_rw [k]
  rw [integral_const_mul,integral_sub_right_eq_self
    (fun z : ℝ => exp (-middle c s t*z^2)),integral_gaussian,
    mul_right_comm,factor hc hs ht]
  rfl

end KSVacuum.Oscillator.Mehler
