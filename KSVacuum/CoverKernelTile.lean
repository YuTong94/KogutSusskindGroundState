import KSVacuum.CoverKernelPair
import KSVacuum.CoverKernelCopies

/-!
# Counting second derivative occurrences in a repeated fundamental domain
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
variable {I A Ω : Type} {r : ℕ}


/-- A translate of the original lift, read in the larger torus. -/
def placed (x : Lift I) (z : Grid.Sites r r r) : Copies I r :=
  (x.1,residue r x.2 + z)

def choice (x : Lift I) (i : Copies I r) : Grid.Sites r r r :=
  i.2 - residue r x.2

theorem placed_eq (x : Lift I) (z : Grid.Sites r r r) (i : Copies I r) :
    placed x z = i ↔ x.1 = i.1 ∧ z = choice x i := by
  cases i
  rw [placed,Prod.mk.injEq,choice,eq_sub_iff_add_eq,add_comm z]

theorem project_placed (x y : Lift I) (i : Copies I r) :
    (box I r).project (translate y (((box I r).lift i).2 - x.2)) = placed y (choice x i) := by
  have e : residue r (((box I r).lift i).2) = i.2 :=
    congrArg Prod.snd ((box I r).section_eq i)
  have u (a b c : Sheet) : residue r (a+(b-c)) = residue r a + (residue r b - residue r c) := by
    simp [residue]
  refine Prod.ext rfl ?_
  change residue r (y.2 + (((box I r).lift i).2 - x.2)) = residue r y.2 + (i.2 - residue r x.2)
  rw [u,e]

theorem placed_sum [NeZero r] (b : Fin 2 → Lift I) (g : ℝ) (i j : Copies I r) :
    (∑ z : Grid.Sites r r r, if (fun a => placed (b a) z) = ![j,i] then g else 0) =
      if (b 1).1 = i.1 ∧ (box I r).project (translate (b 0)
        (((box I r).lift i).2 - (b 1).2)) = j then g else 0 := by
  rw [sum_eq_single (choice (b 1) i)]
  · rw [project_placed]
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    apply propext
    constructor
    · intro e
      exact ⟨((placed_eq _ _ i).mp (congrFun e 1)).1,congrFun e 0⟩
    rintro ⟨u,v⟩
    funext a
    fin_cases a
    · exact v
    exact (placed_eq _ _ _).mpr ⟨u,rfl⟩
  · intro z _ e
    exact ite_eq_right fun h => e ((placed_eq _ _ i).mp (congrFun h 1)).2
  exact fun h => (h (mem_univ _)).elim

end Sheets

end KSVacuum.Hessian.Cover
