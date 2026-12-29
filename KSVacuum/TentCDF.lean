import KSVacuum.DrawTail

/-!
# A compact transition with a discrete tent as its first difference
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

theorem draw_avg (P : Draw k → Prop) [DecidablePred P] :
    avg (fun a => if P a then (1:ℝ) else 0) =
      (Fintype.card {a : Draw k // P a} : ℝ) / k^2 := by
  simp [avg,Draw,Fintype.card_subtype,div_eq_inv_mul,sq]

theorem tail_bound (hk : k = 1 ∨ 100 ≤ k) {f : Draw k → ℝ} (h : ∀ a, f a ≤ 1)
    (s : ∀ a, 5*shift a ≤ 2*(k:ℤ) → f a = 0) : avg f ≤ 1/5 := by
  rcases hk with rfl|hk
  · have t : f = fun _ => (0:ℝ) := funext fun a => s a (by unfold shift; omega)
    rw [t,avg_const]
    norm_num
  apply le_trans (b := avg (fun a : Draw k =>
    if 2*(k:ℤ) < 5*shift a then (1:ℝ) else 0))
  · apply avg_mono
    intro a
    split
    · exact h a
    next e => exact (s a (le_of_not_gt e)).le
  rw [draw_avg,div_le_iff₀ (by positivity)]
  have e : 5 * (Fintype.card (High k) : ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast count_tail hk
  change (Fintype.card (High k) : ℝ) ≤ _
  linarith

theorem avg_reverse (f : Draw k → ℝ) :
    avg (fun a : Draw k => f a.swap) = avg f := by
  unfold avg
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin k) (Fin k)) f]
  rfl

def cdf (q : ℕ) (x : ℤ) := avg (fun a : Draw q => if shift a < x then (1:ℝ) else 0)

theorem cdf_zero (h : x ≤ -(k:ℤ)) : cdf k x = 0 := by
  have e (a : Draw k) : ¬ shift a < x := by unfold shift; omega
  simp [cdf,e,avg]

theorem cdf_one (hk : 0 < k) (h : (k:ℤ) ≤ x) : cdf k x = 1 := by
  have e (a : Draw k) : shift a < x := by unfold shift; omega
  let := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Draw k) by simp [Draw,hk])
  simp only [cdf,e,ite_eq_left,avg_const]

theorem cdf_step (k : ℕ) (x : ℤ) : cdf k (x+1) - cdf k x = tent k x := by
  have e (a : Draw k) :
      (if shift a < x+1 then (1:ℝ) else 0) - (if shift a < x then 1 else 0) =
      if shift a = x then 1 else 0 := by
    split_ifs <;> first | norm_num1; done | omega
  rw [cdf,cdf,← avg_sub]
  simp_rw [e]
  rw [draw_avg,draw_count,tent]

end KSVacuum.Uneven
