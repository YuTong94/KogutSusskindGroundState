import KSVacuum.TentCDF

/-!
# First and second finite differences of the transition
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

def rise (k : ℕ) (x : ℤ) := cdf (max 1 (k/20)) (x - (k/2:ℕ))
def bump (k : ℕ) (x : ℤ) := (k:ℝ) * (rise k (x+1) - rise k x)

variable (hk : k = 1 ∨ 100 ≤ k)

theorem rise_range (k : ℕ) (x : ℤ) : rise k x ∈ Set.Icc (0:ℝ) 1 := by
  let : NeZero (max 1 (k/20)) := ⟨by omega⟩
  unfold rise cdf
  constructor
  · apply le_trans (avg_const (ι := Draw (max 1 (k/20))) (0:ℝ)).symm.le
    apply avg_mono
    intro a
    split <;> norm_num
  apply le_trans _ (avg_const (ι := Draw (max 1 (k/20))) (1:ℝ)).le
  apply avg_mono
  intro a
  split <;> norm_num

include hk in
theorem rise_zero (e : 100*x ≤ 43*(k:ℤ)) : rise k x = 0 :=
  by
    rcases hk with rfl|hk
    · have b (a : Draw 1) : ¬ shift a < x := by unfold shift; omega
      change cdf 1 (x - ((0:ℕ):ℤ)) = 0
      simp [cdf,b,avg]
    exact cdf_zero (by omega)

include hk in
theorem rise_one (e : 56*(k:ℤ) ≤ 100*x) : rise k x = 1 :=
  cdf_one (by omega) (by omega)

theorem bump_eq (k : ℕ) (x : ℤ) :
    bump k x = (k:ℝ)*tent (max 1 (k/20)) (x - (k/2:ℕ)) := by
  rw [bump,rise,rise,add_sub_right_comm,cdf_step]

theorem tent_diff (n : ℕ) (x : ℤ) : |tent n (x+1) - tent n x| ≤ 1/(n:ℝ)^2 := by
  rw [tent,tent,← sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have a : n - (x+1).natAbs ≤ n - x.natAbs + 1 := by omega
  have b : n - x.natAbs ≤ n - (x+1).natAbs + 1 := by omega
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast b
  rw [sub_le_iff_le_add']
  exact_mod_cast a

include hk in
theorem width_lower : (k:ℝ) ≤ 25*(max 1 (k/20):ℕ) := by
  exact_mod_cast (show k ≤ 25*(max 1 (k/20)) by omega)

include hk in
theorem bump_bound (x : ℤ) : |bump k x| ≤ 25 := by
  have h : (0:ℝ) < (max 1 (k/20):ℕ) := by exact_mod_cast (show 0 < max 1 (k/20) by omega)
  rw [bump_eq,tent,abs_of_nonneg (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul (width_lower hk)
    (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity) (by positivity))
  exact le_of_eq (by ring)

include hk in
theorem bump_diff (x : ℤ) : (k:ℝ) * |bump k (x+1) - bump k x| ≤ 625 := by
  have h : (0:ℝ) < (max 1 (k/20):ℕ) := by exact_mod_cast (show 0 < max 1 (k/20) by omega)
  rw [bump_eq,bump_eq,add_sub_right_comm,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    ← mul_assoc,← sq]
  apply le_trans (mul_le_mul_of_nonneg_left (tent_diff _ _) (sq_nonneg _))
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) (width_lower hk) 2]

end KSVacuum.Uneven
