import KSVacuum.CoverKernelTranslate

/-!
# A fixed lift of one marked occurrence and summation over all remaining lifts
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
variable {I A Ω : Type} {r : ℕ}


/-- Every occurrence of a single term moves by the same period. -/
def moved (p : Fin r → Lift I) (z : Sheet) (a : Fin r) := translate (p a) z

def occurrence (p : Fin r → Lift I) (g : ℝ) (y : Fin r → Lift I) :=
  ∑' z : Sheet, if moved p z = y then g else 0

theorem occurrence_at (p : Fin r → Lift I) (g : ℝ) (y : Fin r → Lift I) (a : Fin r) :
    occurrence p g y = if moved p ((y a).2 - (p a).2) = y then g else 0 := by
  rw [occurrence,tsum_eq_single ((y a).2 - (p a).2)]
  intro z h
  exact ite_eq_right (fun e => h ((translate_eq (y a) (p a) z).mp (congrFun e a)).2)

def anchor (p : Fin r → Lift I) (a : Fin r) (x : Sheet) (i : Fin r) :=
  (p i).2 + (x - (p a).2)

theorem moved_eq (p : Fin r → Lift I) (j : Fin r → I) (a : Fin r) (x : Sheet)
    (s : Fin r → Sheet) :
    moved p (x - (p a).2) = (fun i => (j i,s i)) ↔
      (fun i => (p i).1) = j ∧ s = anchor p a x := by
  constructor
  · intro e
    exact ⟨funext fun i => congrArg Prod.fst (congrFun e i),
      funext fun i => congrArg Prod.snd (congrFun e.symm i)⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem occurrence_lifts (p : Fin r → Lift I) (g : ℝ) (j : Fin r → I)
    (a : Fin r) (x : Sheet) :
    HasSum (fun s : Fin r → Sheet =>
      if s a = x then occurrence p g (fun i => (j i,s i)) else 0)
      (if (fun i => (p i).1) = j then g else 0) := by
  refine (hasSum_ite_eq (anchor p a x) _).congr_fun fun s => ?_
  by_cases h : s a = x
  · rw [ite_eq_left h,occurrence_at _ _ _ a]
    change (if moved p (s a - (p a).2) = (fun i => (j i,s i)) then g else 0) = _
    rw [h]
    by_cases t : s = anchor p a x <;> by_cases e : (fun i => (p i).1) = j <;>
      simp [moved_eq,t,e]
  have t : s ≠ anchor p a x := by
    intro e
    apply h
    rw [e,anchor]
    abel
  rw [ite_eq_right h,ite_eq_right t]

end Sheets

end KSVacuum.Hessian.Cover
