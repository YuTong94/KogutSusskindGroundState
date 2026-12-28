import KSVacuum.TiltedDensity

/-!
# Translation in one coordinate controls exponential moments
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}

theorem shifted (x : I → ℝ) (i : I) (t : ℝ) :
    (∑ j, (x + Pi.single i t : I → ℝ) j ^ 2) = (∑ j, x j ^ 2) + (2*x i*t+t^2) := by
  have e (j : I) : (x + Pi.single i t : I → ℝ) j ^ 2 =
      x j ^ 2 + if j = i then 2*x i*t+t^2 else 0 := by
    by_cases h : j = i
    · subst j
      simp
      ring
    · simp [h]
  simp_rw [e]
  rw [sum_add_distrib]
  simp

def charge (z L a : ℝ) := exp (a^2/(2*z)+L*a)

theorem charge_pos (z L a : ℝ) : 0 < charge z L a := exp_pos _

namespace Potential
variable (h : Potential L V)
include h

theorem compare (z : ℝ) (x : I → ℝ) (i : I) (t : ℝ) :
    weight z V x * exp (-(x i*t)/z) ≤
      charge z L |t| * weight z V (x + Pi.single i t) := by
  unfold charge weight
  rw [← exp_add,← exp_add,exp_le_exp,shifted,sq_abs]
  have q := h.change x i t
  rw [show -((∑ j, x j ^ 2) + (2*x i*t+t^2))/(2*z) =
    -(∑ j, x j ^ 2)/(2*z) + -(x i*t)/z - t^2/(2*z) by ring]
  linarith

theorem both (z : ℝ) (x : I → ℝ) (i : I) (ha : 0 ≤ a) :
    weight z V x * exp (|x i| * a/z) ≤ charge z L a *
      (weight z V (x + Pi.single i a) + weight z V (x + Pi.single i (-a))) := by
  rcases le_total (x i) 0 with n|n
  · have p := h.compare z x i a
    rw [abs_of_nonneg ha] at p
    rw [abs_of_nonpos n,neg_mul]
    exact p.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (weight_pos ..).le) (charge_pos ..).le)
  · have p := h.compare z x i (-a)
    rw [abs_neg,abs_of_nonneg ha,mul_neg,neg_neg] at p
    rw [abs_of_nonneg n]
    exact p.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (weight_pos ..).le) (charge_pos ..).le)

end Potential

end KSVacuum.Perturbed
