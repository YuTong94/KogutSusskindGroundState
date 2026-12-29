import KSVacuum.ForestRouting

/-!
# The unique anchor at the end of a descending parent chain
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest

variable {V E G : Type} (t : Tree V)


def Tree.root (v : V) : V := if _h : t.d v = 0 then v else Tree.root (t.p v)
termination_by t.d v
decreasing_by exact t.drop _ _h

theorem Tree.root_of_zero (v : V) (h : t.d v = 0) : t.root v = v := by
  rw [root,dite_eq_left h]

theorem Tree.root_step (v : V) (h : t.d v ≠ 0) : t.root v = t.root (t.p v) := by
  rw [root,dite_eq_right h]

theorem Tree.root_zero (v : V) : t.d (t.root v) = 0 := by
  induction v using (measure t.d).wf.induction with
  | h v ih =>
    by_cases e : t.d v = 0
    · rwa [t.root_of_zero v e]
    rw [t.root_step v e]
    exact ih _ (t.drop _ e)

end KSVacuum.Haar.Forest
