import KSVacuum.HaarCompletion
import KSVacuum.AngularLog
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tapering one link logarithm in a small-link frame, §4.1
-/

noncomputable section
open Set NormedSpace
open scoped Quaternion
namespace KSVacuum.Bands.Geometry
open Haar

variable {r s t d e : ℝ} {u v : GroupQ}

def logLink (u : GroupQ) := (1/2:ℝ) • angularLog (reprQ u)

theorem log_skew (u : GroupQ) : (logLink u).re = 0 := by
  simp [logLink,(angularLog_spec (repr_unit u)).1]

theorem log_exp (u : GroupQ) : exp (logLink u) = reprQ u :=
  (angularLog_spec (repr_unit u)).2.2

theorem size (h : ‖reprQ u - 1‖ ≤ r) : ‖logLink u‖ ≤ 2*r := by
  rw [logLink,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    (angularLog_spec (repr_unit u)).2.1]
  have hp := (norm_nonneg _).trans h
  linarith [(chord_round (repr_unit u)).2.trans
    (mul_le_mul Real.pi_lt_four.le h (norm_nonneg _) (by norm_num))]

def taper (s : ℝ) (u : GroupQ) :=
  Haar.unit (exp (s • logLink u)) (angular_exp_norm (log_skew u) s)

theorem taper_one (u : GroupQ) : taper 1 u = u := by
  apply Subtype.ext
  change exp ((1:ℝ) • logLink u) = reprQ u
  rw [one_smul, log_exp]

theorem taper_zero (u : GroupQ) : taper 0 u = 1 := by
  apply Subtype.ext
  change exp ((0:ℝ) • logLink u) = (1:ℍ)
  rw [zero_smul,exp_zero]

theorem initial (h : ‖reprQ u - 1‖ ≤ r) : Approx (reprQ u) (logLink u) (2*r) := by
  have a := (Approx.exponential (log_skew u)).mono (size h)
  rwa [log_exp] at a

theorem tapered (hs : s ∈ Icc (0:ℝ) 1) (h : ‖reprQ u - 1‖ ≤ r) :
    Approx (reprQ (taper s u)) (s • logLink u) (2*r) := by
  apply (Approx.exponential (by simp [log_skew])).mono
  rw [norm_smul_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (size h)

theorem slow (h : ‖reprQ u - 1‖ ≤ r) (hd : |t-s| ≤ r) :
    ‖t • logLink u - s • logLink u‖ ≤ 2*r^2 := by
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul hd (size h) (norm_nonneg _) ((abs_nonneg _).trans hd)).trans_eq (by ring)

end KSVacuum.Bands.Geometry
