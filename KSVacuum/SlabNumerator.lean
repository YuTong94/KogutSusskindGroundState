import KSVacuum.SlabHyperbolic

/-!
# Bounds after removal of the apparent zero in the symbol
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}

def numerator (x t : ℝ) := 2*x*(cosh x-t) - 2*(1-t)*sinh x

theorem numerator_mono (a : 0 ≤ x) : Monotone (numerator x) := by
  intro r s h
  unfold numerator
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (self_le_sinh_iff.mpr a))]

theorem left_formula (x : ℝ) : numerator (2*x) (-1) = 8 * cosh x * excess x := by
  rw [numerator,cosh_two_mul,sinh_two_mul,sinh_sq,excess]
  ring

theorem left_lower (a : 0 ≤ x) :
    (2*x)^2 * sinh (2*x) ≤ (3+(2*x)^2) * numerator (2*x) (-1) := by
  rw [sinh_two_mul,left_formula]
  have q := (excess_lower a).trans (mul_le_mul_of_nonneg_right
    (show 3+x^2 ≤ 3+(2*x)^2 by nlinarith) (excess_pos a))
  linarith only [mul_le_mul_of_nonneg_right q (cosh_pos x).le]

theorem right_upper (a : 0 ≤ x) :
    numerator (2*x) 1 ≤ (2*x)^2 * sinh (2*x) := by
  rw [numerator,cosh_two_mul,sinh_two_mul,cosh_sq]
  have q := excess_pos a
  unfold excess at q
  linarith only [mul_nonneg (mul_nonneg a (sinh_nonneg_iff.mpr a)) q]

theorem numerator_bounds (a : 0 ≤ x) (b : t ∈ Set.Icc (-1:ℝ) 1) :
    x^2 * sinh x ≤ (3+x^2) * numerator x t ∧ numerator x t ≤ x^2 * sinh x := by
  have q : 0 ≤ x/2 := by positivity
  have l := left_lower q
  have r := right_upper q
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at l r
  exact ⟨l.trans (mul_le_mul_of_nonneg_left (numerator_mono a b.1) (by positivity)),
    (numerator_mono a b.2).trans r⟩

end KSVacuum.Uneven.Slab
