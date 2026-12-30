import KSVacuum.WeakGaussianPortion

/-!
# An unfolded row of the colored matrix acting on a ring
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open KSVacuum.Hessian.Cover
open CircleLog

namespace Cells

variable {P I J : Type} {α B : ℝ}

open Matrix
variable [Fintype J] [DecidableEq J] {T : ℕ}
  (h : 0 < T) (O : Rotation J) (z : Space I T × J → ℝ)

theorem sum_portions {v : ℤ → ℝ} (q : Summable v) (d : ℤ) (a b : J) :
    Summable (portion T O v d a b) := by
  refine q.abs.of_norm_bounded fun m => ?_
  rw [Real.norm_eq_abs,portion]
  split
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (orthogonal _ _ _)
  · rw [abs_zero]
    exact abs_nonneg _

theorem image_row {v : ℤ → ℝ} (q : Summable v) (s : Fin T) (j : I) (a : J) :
    (∑ t : Fin T, ∑ b : J, colors T O v ((s.val:ℤ)-t.val) a b * z ((j,t),b)) =
      ∑' m, v m * continuation h O z j (s.val+m) a := by
  let f (t : Fin T) (b : J) (m : ℤ) :=
    portion T O v ((s.val:ℤ)-t.val) a b m * z ((j,t),b)
  have g (t : Fin T) (b : J) : Summable (f t b) :=
    (sum_portions O q _ a b).mul_right _
  have k (t : Fin T) : Summable (fun m => ∑ b, f t b m) :=
    summable_sum (fun b _ => g t b)
  calc
    _ = ∑ t, ∑' m, ∑ b, f t b m := by
      refine sum_congr rfl fun t _ => ?_
      rw [Summable.tsum_finsetSum (fun b _ => g t b)]
      simp only [colors,Matrix.of_apply,f,tsum_mul_right]
    _ = _ := by
      rw [← Summable.tsum_finsetSum (fun t _ => k t)]
      exact tsum_congr fun m => portion_sum h O z s j v a m

variable [Fintype I]

def cap (z : Space I T × J → ℝ) := ∑ i, ∑ a, |z (i,a)|

omit [DecidableEq J] in
theorem cap_nonneg : 0 ≤ cap z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem continuation_le (i : I) (t : ℤ) (a : J) :
    |continuation h O z i t a| ≤ cap z := by
  rw [continuation,mulVec,dotProduct]
  apply (abs_sum_le_sum_abs ..).trans
  have b : (∑ k, |z ((i,residue h t),k)|) ≤ cap z :=
    single_le_sum (f := fun i => ∑ k, |z (i,k)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ _)
  apply le_trans _ b
  apply sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (orthogonal _ _ _)

end Cells

end KSVacuum.Weak.Gaussian
