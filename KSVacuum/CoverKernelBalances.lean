import KSVacuum.CoverKernelMatching

/-!
# Combining uniform periodic error and exponential decay in a marked label
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}


theorem relax {u v w : ℝ} (b : 0 ≤ B) (c : B ≤ C) (e : v ≤ w)
    (h : |u| ≤ B * exp v) : |u| ≤ C * exp w :=
  h.trans (mul_le_mul c (exp_le_exp.mpr e) (exp_pos _).le (b.trans c))

theorem share {u v w : ℝ} (b : 0 ≤ B) (c : 0 ≤ C)
    (h : |u| ≤ B * exp v) (e : |u| ≤ C * exp w) :
    |u| ≤ (B+C) * exp (v/2) * exp (w/2) := by
  rw [mul_assoc,← exp_add]
  rcases le_total v w with s|s
  · exact relax b (le_add_of_nonneg_right c) (by linarith only [s]) h
  exact relax c (le_add_of_nonneg_left b) (by linarith only [s]) e

theorem far {u t : ℝ} (b : 0 ≤ B) (a : 0 ≤ β) (r : α ≤ β) (s : 0 ≤ S) (d : S ≤ t)
    (e : |u| ≤ B * exp (-β*t)) :
    |u| ≤ B * exp (-(α/2)*S) * exp (-(β/2)*t) := by
  rw [mul_assoc,← exp_add]
  exact relax b le_rfl (by linarith only [mul_le_mul_of_nonneg_right r s,
    mul_le_mul_of_nonneg_left d a]) e

variable [Fintype X] {f : X → ℝ} {t : X → ℝ}

theorem shell_sum (b : 0 ≤ B) (s : ∑ i, exp (-(β/2)*t i) ≤ D) (u : Finset X)
    (h : ∀ i ∈ u, |f i| ≤ B * exp (-(β/2)*t i)) :
    |∑ i ∈ u, f i| ≤ B * D := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_univ_sum_of_nonneg (fun _ => (exp_pos _).le)).trans s) b

theorem tail_sum (b : 0 ≤ B) (a : 0 ≤ β) (r : α ≤ β) (s : 0 ≤ S)
    (o : ∑ i, exp (-(β/2)*t i) ≤ D)
    (e : ∀ i, |f i| ≤ B * exp (-β*t i)) :
    |∑ i, f i - ∑ i with t i < S, f i| ≤ B * exp (-(α/2)*S) * D := by
  have k := sum_filter_add_sum_filter_not (s := (univ : Finset X)) (fun i => t i < S) f
  rw [← k,add_sub_cancel_left]
  exact shell_sum (by positivity) o _ fun i hi =>
    far b a r s (le_of_not_gt (mem_filter.mp hi).2) (e i)

end Compare

end KSVacuum.Hessian.Cover
