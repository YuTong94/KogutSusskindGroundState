import KSVacuum.RectForestRule

/-!
# White rectangular cells walk to their own anchors in coordinate order
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

namespace Mesh
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

theorem white (u : P.height x ≠ 0) (h : P.blackCell x = false) :
    P.parentCell (P.parent x) = P.parentCell x ∧
    P.east.coord (P.parent x).1 + P.north.coord (P.parent x).2.1 +
      P.time.coord (P.parent x).2.2 + 1 =
        P.east.coord x.1 + P.north.coord x.2.1 + P.time.coord x.2.2 := by
  rw [ne_eq,height_zero,rooted] at u
  by_cases a : P.east.coord x.1 ≠ 0
  · have q := P.east.back _ a
    simp [parentCell,parent,h,backDir,a,step,q.1]
    omega
  by_cases b : P.north.coord x.2.1 ≠ 0
  · have q := P.north.back _ b
    simp [parentCell,parent,h,backDir,a,b,step,q.1]
    omega
  have q := P.time.back x.2.2 (by omega)
  simp [parentCell,parent,h,backDir,a,b,step,q.1]
  omega

theorem white_step (u : P.height x ≠ 0) (h : P.blackCell x = false) :
    P.height (P.parent x) + 1 = P.height x ∧ ¬P.onBlack (P.parent x) := by
  obtain ⟨a,b⟩ := P.white x u h
  have q : P.blackCell (P.parent x) = false := by rw [blackCell,a]; exact h
  refine ⟨?_,by simp [onBlack,q]⟩
  simp only [height,q,h,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> omega

end Mesh

end KSVacuum.Haar.Forest.Rect
