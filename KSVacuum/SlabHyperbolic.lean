import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import KSVacuum.ChannelApproximation

/-!
# Uniform lower and upper bounds for the transverse coefficient

The real time angle enters the excess stiffness only through its cosine.
The lower endpoint at cosine minus one has a cancellation at small p.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}

theorem increasing_from_zero {f d : ℝ → ℝ} (a : ∀ x, HasDerivAt f (d x) x)
    (b : ∀ x, 0 ≤ x → 0 ≤ d x) (h : 0 ≤ x) : f 0 ≤ f x := by
  have q := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    (show ContinuousOn f _ from (continuous_iff_continuousAt.mpr fun y =>
      (a y).continuousAt).continuousOn) (fun y _ => (a y).hasDerivWithinAt)
    (fun y hy => b y (interior_subset hy))
  exact q (show 0 ∈ Set.Ici (0:ℝ) by simp) (Set.mem_Ici.mpr h) h

def excess (x : ℝ) := x * cosh x - sinh x

theorem excess_deriv (x : ℝ) : HasDerivAt excess (x * sinh x) x := by
  have a := ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
  convert a using 1
  · rfl
  ring

theorem excess_pos (a : 0 ≤ x) : 0 ≤ excess x := by
  have q := increasing_from_zero (d := fun x => x*sinh x) excess_deriv
    (fun _ h => mul_nonneg h (sinh_nonneg_iff.mpr h)) a
  simpa [excess] using q

def remainder (x : ℝ) := (3+x^2)*excess x - x^2*sinh x

theorem remainder_deriv (x : ℝ) :
    HasDerivAt remainder (x * excess x + x^3 * sinh x) x := by
  have q := (hasDerivAt_id' x).pow 2
  have a := ((q.const_add 3).mul (excess_deriv x)).sub (q.mul (hasDerivAt_sinh x))
  convert a using 1
  · rfl
  simp only [excess]
  norm_num
  ring

theorem excess_lower (a : 0 ≤ x) : x^2*sinh x ≤ (3+x^2)*excess x := by
  have q := increasing_from_zero (d := fun x => x * excess x + x^3 * sinh x)
    remainder_deriv (fun y hy => add_nonneg (mul_nonneg hy (excess_pos hy))
      (mul_nonneg (by positivity) (sinh_nonneg_iff.mpr hy))) a
  simpa [remainder,excess,sub_nonneg] using q

end KSVacuum.Uneven.Slab
