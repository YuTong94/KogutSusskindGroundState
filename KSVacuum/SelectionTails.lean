import KSVacuum.PhaseResolution

/-!
# One-sided summation of the inverse-square Fourier error tails
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open Fourier

set_option maxRecDepth 8000

def tail (x : ℝ) := if 256 ≤ x then 1/(4*x^2) else 0
def envelope (x : ℝ) := 1/(4*max 255 x)

theorem envelope_range (x : ℝ) : 0 ≤ envelope x ∧ envelope x ≤ 1/1020 := by
  have k : (255:ℝ) ≤ max 255 x := le_max_left _ _
  exact ⟨by unfold envelope; positivity,one_div_le_one_div_of_le (by norm_num)
    (by linarith only [k])⟩

theorem tail_nonneg (x : ℝ) : 0 ≤ tail x := by unfold tail; split <;> positivity

theorem tail_bound (x : ℝ) : tail x ≤ envelope (x-1) - envelope x := by
  unfold tail envelope
  split
  · next h =>
    rw [max_eq_right (by linarith : 255 ≤ x-1),max_eq_right (by linarith : 255 ≤ x)]
    have p : 0 < x := by linarith
    have k : 0 < x-1 := by linarith
    field_simp
    linarith
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  linarith

theorem left_tail (M : ℕ) (x : ℝ) :
    (∑ j : Fin M, tail (x-j.val)) ≤ 1/1020 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => tail (x-j))]
  let f (j : ℕ) := envelope (x-j)
  calc
    _ ≤ ∑ j ∈ range M, (f (j+1)-f j) := by
      refine sum_le_sum fun j _ => ?_
      simpa only [f,Nat.cast_add,Nat.cast_one,← sub_sub] using tail_bound (x-j)
    _ ≤ _ := by
      rw [sum_range_sub]
      exact (sub_le_self _ (envelope_range _).1).trans (envelope_range _).2

theorem right_tail (M : ℕ) (x : ℝ) :
    (∑ j : Fin M, tail (j.val-x)) ≤ 1/1020 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => tail (j-x))]
  let f (j : ℕ) := envelope (j-x-1)
  calc
    _ ≤ ∑ j ∈ range M, (f j-f (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      simp only [f,Nat.cast_add,Nat.cast_one,show (j:ℝ)+1-x-1 = j-x by ring]
      exact tail_bound _
    _ ≤ _ := by
      rw [sum_range_sub']
      exact (sub_le_self _ (envelope_range _).1).trans (envelope_range _).2

end KSVacuum.Measurement.Selection
