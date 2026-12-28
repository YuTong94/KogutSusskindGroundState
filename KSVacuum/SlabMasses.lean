import KSVacuum.SlabSeries

/-!
# A positive sum of spatial resolvents for every real time frequency
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {c p t : ℝ}

/-- The integer label n stands for frequency (n+1)π/c. -/
def mass (c : ℝ) (n : ℕ) := ((n:ℝ)+1)*π/c
def spectralWeight (c t : ℝ) (n : ℕ) := (if Even n then 1+t else 1-t) * (4/c)

theorem mass_ge (hc : 0 < c) (n : ℕ) : π/c ≤ mass c n :=
  div_le_div_of_nonneg_right (le_mul_of_one_le_left pi_pos.le (by simp)) hc.le

theorem mass_pos (hc : 0 < c) (n : ℕ) : 0 < mass c n :=
  (div_pos pi_pos hc).trans_le (mass_ge hc n)

theorem spectralWeight_nonneg (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) :
    0 ≤ spectralWeight c t n := by
  apply mul_nonneg _ (by positivity)
  split <;> linarith [ht.1,ht.2]

theorem weight_fraction (hc : 0 < c) (p t : ℝ) (n : ℕ) :
    spectralWeight c t n / (mass c n ^ 2 + p^2) =
      (if Even n then 1+t else 1-t) * fractionTerm c p n := by
  unfold spectralWeight mass fractionTerm denominator
  rw [show (((n:ℝ)+1)*π/c)^2 + p^2 =
      ((c*p)^2 + ((n+1:ℝ)*π)^2)/c^2 by field_simp; ring]
  field_simp

/-- A real-frequency spatial representation. All summands are nonnegative
for −1 ≤ t ≤ 1. It also gives the removable value at p = 0. -/
theorem stiffness_series (hc : 0 < c) (hp : 0 ≤ p) (t : ℝ) :
    HasSum (fun n => spectralWeight c t n / (mass c n ^ 2 + p^2)) (stiffness c p t) := by
  rw [split_total hc hp, show (1+t)*total c p - t*total (c/2) p =
    (1+t)*(total c p - total (c/2) p/2) + (1-t)*(total (c/2) p/2) by ring]
  apply HasSum.even_add_odd
  · refine ((odd_series hc hp).mul_left (1+t)).congr_fun fun n => ?_
    simp [weight_fraction hc]
  · refine ((even_series hc hp).mul_left (1-t)).congr_fun fun n => ?_
    simp [weight_fraction hc]

end KSVacuum.Uneven.Slab
