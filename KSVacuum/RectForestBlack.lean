import KSVacuum.RectForestWhite

/-!
# Black cells cross the first boundary before walking to a white anchor
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

namespace Mesh
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)
variable [NeZero n] [NeZero N]

theorem black_step (u : P.height x ≠ 0) (h : P.blackCell x = true) :
    P.height (P.parent x) + 1 = P.height x ∧ ¬P.onBlack (P.parent x) := by
  rw [ne_eq,height_zero,rooted] at u
  rw [parent,ite_eq_left h]
  by_cases b : P.east.coord x.1 + 1 < P.east.length (P.east.owner x.1)
  · obtain ⟨a,d⟩ := P.east.forward _ b
    have e : P.parentCell (x + step 0) = P.parentCell x := by
      simp [parentCell,step,a]
    have s : P.blackCell (x + step 0) = true := by rw [blackCell,e]; exact h
    simp only [onBlack,rooted,height,s,h,↓reduceIte,and_true]
    simp [step,a,d]
    split_ifs <;> omega
  obtain ⟨a,d⟩ := P.east.across _ b
  have e : P.parentCell (x + step 0) = P.parentCell x + step 0 := by
    simp [parentCell,step,a]
  have s : P.blackCell (x + step 0) = false := by
    rw [blackCell,e]
    exact P.adjacent _ _ h
  have t := P.east.below x.1
  simp only [onBlack,height,s,h,Bool.false_eq_true,↓reduceIte,and_false,not_false_eq_true,and_true]
  simp [step,d]
  split_ifs <;> omega

variable [NeZero m] [NeZero l] [NeZero M] [NeZero T]

theorem advance (u : P.height x ≠ 0) :
    P.height (P.parent x) + 1 = P.height x ∧ ¬P.onBlack (P.parent x) := by
  cases a : P.blackCell x
  · exact P.white_step x u a
  exact P.black_step x u a

theorem avoids (u : P.height x ≠ 0) : ¬P.reserved (P.link x) := by
  have h : ¬P.onBlack x := fun b => u ((P.height_zero _).mpr b.1)
  have q := (P.advance x u).2
  have r := P.link_ends x
  split at r <;> rw [Prod.mk.injEq] at r <;> simp [reserved,r.1,r.2,h,q]

end Mesh

end KSVacuum.Haar.Forest.Rect
