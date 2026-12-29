import KSVacuum.CoverKernelTranslate
import KSVacuum.CoverKernelSurplus

/-!
# Rooted sums over one period and over the fixed lift
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets

open Local Local.Block
variable {I A B Ω Ξ : Type} {α C D : ℝ}
variable {n m l : ℕ} {p : I → Grid.Sites n m l}
variable {P : Block (Lift I) A Ω} {Q : Block (Lift I) B Ξ}


open Connected

/-- Data on the assignments modulo translation, with the actual lifted path lengths. -/
structure Rooted (p : I → Grid.Sites n m l) (P : Block (Lift I) A Ω) (α C : ℝ) : Prop where
  rate : 0 ≤ α
  cost : 0 ≤ C
  paths : P.Covers (grid p).d
  marked : Marked (base P) α C

theorem Rooted.connected (h : Rooted p P α C) : Connected (grid p) (roll P) α C := by
  refine ⟨h.rate,h.cost,?_,marked_roll h.marked⟩
  rintro ⟨u,z⟩ e a b
  exact (translate_distance p (P.pos u a) (P.pos u b) z).trans_le (h.paths u e a b)

theorem projected_term (P : Block (Lift I) A Ω) (R : A → A → Prop) (a : A)
    (x : Lift I) (u : Ω) :
    HasSum (fun z => term (roll P) (quotient I).project R a x (u,z))
      (term (base P) id R a x.1 u) := by
  refine (hasSum_ite_eq (x.2 - (P.pos u a).2) _).congr_fun fun z => ?_
  have v : agrees (roll P) (quotient I).project R (u,z) ↔ agrees (base P) id R u := Iff.rfl
  by_cases e : z = x.2 - (P.pos u a).2
  · rw [ite_eq_left e,term,term]
    exact ite_congr (propext (and_congr
      ((translate_eq x (P.pos u a) z).trans (and_iff_left e)) v))
      (fun _ => rfl) (fun _ => rfl)
  have t : (roll P).pos (u,z) a ≠ x := fun w => e ((translate_eq x (P.pos u a) z).mp w).2
  rw [ite_eq_right e,term,ite_eq_right (fun k => t k.1)]

theorem Rooted.projected (h : Rooted p P α C) (R : A → A → Prop) (a : A) (x : Lift I) :
    value (base P) id R a x.1 = value (roll P) (quotient I).project R a x := by
  rw [value,value,(h.connected.summable (quotient I).project R a x).tsum_prod]
  exact tsum_congr (fun u => (projected_term P R a x u).tsum_eq.symm)

/-- No exact trace equality is used. The extra identifications have a quantitative cost. -/
theorem Rooted.compare (h : Rooted p P α C) (R : A → A → Prop) (a : A) (x : Lift I) :
    |value (base P) id R a x.1 - value (roll P) id R a x| ≤
      exp (-(α/2)*(shortest n m l:ℝ))*C := by
  rw [h.projected R a x]
  exact h.connected.difference (separated p) R a x

end Sheets

end KSVacuum.Hessian.Cover
