import KSVacuum.CoarseFrameLine

/-!
# Three-segment estimates for each subbox of the displacement cube
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open TreeChart

variable {D m : ℕ} {L : ℝ} {F : Offset → ℝ} {z w : Offset}

theorem Variation.cube (b : Variation D L F) (a : InBox z D) (v : InBox w D) :
    |F z - F w| ≤
      ((z 0-w 0).natAbs:ℝ)*L + (z 1-w 1).natAbs*L + (z 2-w 2).natAbs*L := by
  let u := Function.update z 0 (w 0)
  let y := Function.update u 1 (w 1)
  have s : InBox u D := inBox_update a 0 (v 0)
  have t : InBox y D := inBox_update s 1 (v 1)
  have r : Function.update y 2 (w 2) = w := by
    funext i
    fin_cases i <;> simp [y,u]
  refine (abs_sub_le _ (F y) _).trans (add_le_add ?_ ?_)
  · refine (abs_sub_le _ (F u) _).trans (add_le_add (b.update a 0 (v 0)) ?_)
    have g := b.update s 1 (v 1)
    rw [show u 1 = z 1 by simp [u]] at g
    exact g
  have g := b.update t 2 (v 2)
  rw [r,show y 2 = z 2 by simp [y,u]] at g
  exact g

theorem Variation.bins (b : Variation D (L/D) F) (h : 0 < D) (p : 0 < m)
    (u : 0 ≤ L) (a : InBox z D) (v : InBox w D) (g : boxLabel h m z a = boxLabel h m w v) :
    |F z - F w| ≤ 3*L/m := by
  have t (i : Fin 3) : ((z i-w i).natAbs:ℝ) * (L/D) ≤ L/m := by
    rw [le_div_iff₀ (by positivity),← mul_div_assoc,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left (same_label h a v g i) u
  exact (b.cube a v).trans (by
    rw [mul_div_assoc]
    linarith only [t 0,t 1,t 2])

end KSVacuum.Haar.Forest.Rect.CoarseFrame
