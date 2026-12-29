import KSVacuum.CoarseFrameGrid
import KSVacuum.CoarseFrameBins

/-!
# More perturbation choices than local subboxes, uniformly in the side length
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

structure Packing (ε L : ℝ) where
  m : ℕ
  p : ℕ
  t : ℝ
  d : ℝ
  step : 0 < t
  bins : 0 < p
  small : scale₄ * (m*t) ≤ ε
  distance : 0 < d
  room : scale₄ * (d + 3*L/p + d) < t
  count : Fintype.card (BoxCode p) < Fintype.card (Code m)

theorem packing_count (k m : ℕ) (h : (2*k+1)^3 < m) :
    Fintype.card (BoxCode (k*m)) < Fintype.card (Code m) := by
  have a : 0 < m := Nat.zero_le _ |>.trans_lt h
  have b : 2*(k*m)+1 ≤ (2*k+1)*m := by
    rw [add_mul,one_mul,mul_assoc]
    omega
  simp only [Code,BoxCode,Fintype.card_fun,Fintype.card_fin]
  refine (Nat.pow_le_pow_left b 3).trans_lt ?_
  rw [mul_pow,show m^4 = m*m^3 by ring]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity)

theorem packing_exists {ε L : ℝ} (u : 0 < ε) (v : 0 ≤ L) :
    Nonempty (Packing ε L) := by
  have b := scale₄_pos
  obtain ⟨k,hk⟩ := exists_nat_gt (6*L*scale₄^2/ε)
  have k₀ : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_of_le_of_lt (by positivity) hk)
  let m := (2*k+1)^3+1
  have m₀ : 0 < m := Nat.succ_pos _
  let t := ε/(scale₄*m)
  have t₀ : 0 < t := by unfold t; positivity
  have b₁ : 3*L/((k*m:ℕ):ℝ) < t/(2*scale₄) := by
    rw [Nat.cast_mul]
    unfold t
    have v₁ := (div_lt_iff₀ u).mp hk
    field_simp
    linarith only [v₁]
  refine ⟨m,k*m,t,t/(8*scale₄),t₀,by positivity,?_,by positivity,?_,
    packing_count k _ (Nat.lt_succ_self _)⟩
  · exact le_of_eq (by unfold t; field_simp)
  refine (mul_lt_mul_of_pos_left
    (add_lt_add_left (add_lt_add_right b₁ _) _) b).trans_le ?_
  rw [show scale₄ * (t/(8*scale₄) + t/(2*scale₄) + t/(8*scale₄)) = 3*t/4 by field_simp; ring]
  linarith only [t₀]

end KSVacuum.Haar.Forest.Rect.CoarseFrame
