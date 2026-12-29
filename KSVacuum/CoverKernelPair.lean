import KSVacuum.CoverKernelVariation

/-!
# The unique displacement for a pair of derivative labels
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
variable {I A Ω : Type} {r : ℕ}

open Coordinates
variable [Fintype I] [Fintype A] [Fintype Ω]
variable {F : Ω → (A → ℝ) → ℝ} {p : Ω → A → Lift I} {v : I → ℝ}


omit [Fintype I] in
theorem pair_value (b : Fin 2 → Lift I) (g : ℝ) (x y : Lift I) :
    occurrence b g ![y,x] =
      if (b 1).1 = x.1 ∧ translate (b 0) (x.2 - (b 1).2) = y then g else 0 := by
  rw [occurrence_at b g _ 1]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  apply propext
  change moved b (x.2 - (b 1).2) = ![y,x] ↔ _
  constructor
  · intro e
    exact ⟨((translate_eq x (b 1) (x.2 - (b 1).2)).mp (congrFun e 1)).1,congrFun e 0⟩
  rintro ⟨u,v⟩
  funext i
  fin_cases i
  · exact v
  exact (translate_eq x (b 1) _).mpr ⟨u,rfl⟩

omit [Fintype I] in
theorem pair_invariant (b : Fin 2 → Lift I) (g : ℝ) (i j : I) (x y z : Sheet) :
    occurrence b g ![(j,y+z),(i,x+z)] = occurrence b g ![(j,y),(i,x)] := by
  rw [pair_value,pair_value]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  apply propext
  simp only [translate,Prod.mk.injEq]
  rw [show (b 0).2 + (x+z-(b 1).2) = (b 0).2 + (x-(b 1).2) + z by abel,
    add_left_inj]

omit [Fintype I] in
theorem hessian_invariant (p : Ω → A → Lift I) (F : Ω → (A → ℝ) → ℝ) (v : I → ℝ) :
    Invariant (hessian p F v) := by
  intro i x j y z
  exact sum_congr rfl fun u _ => sum_congr rfl fun b _ =>
    pair_invariant (fun a => p u (b a)) (Coordinates.entry (F u) (sample (p u) v) b) i j x y z

omit [Fintype I] in
theorem pair_mask {J : Type} [DecidableEq J] (q : Period (Lift I) J)
    (b : Fin 2 → Lift I) (g : ℝ) (x : Lift I) (j : J) :
    HasSum (fun y => if q.project y = j then occurrence b g ![y,x] else 0)
      (if (b 1).1 = x.1 ∧ q.project (translate (b 0) (x.2 - (b 1).2)) = j then g else 0) := by
  let w := translate (b 0) (x.2 - (b 1).2)
  refine (hasSum_ite_eq w _).congr_fun fun y => ?_
  rw [pair_value]
  change (if q.project y = j then (if (b 1).1 = x.1 ∧ w = y then g else 0) else 0) =
    if y = w then (if (b 1).1 = x.1 ∧ q.project w = j then g else 0) else 0
  by_cases a : y = w
  · subst y
    by_cases d : q.project w = j <;> simp [d]
  simp [a,Ne.symm a]

end Sheets

end KSVacuum.Hessian.Cover
