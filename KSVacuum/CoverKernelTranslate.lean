import KSVacuum.CoverKernelSheets
import KSVacuum.CoverKernelMarked

/-!
# Pinning one occurrence uniquely chooses a period translate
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


def translate (x : Lift I) (z : Sheet) : Lift I := (x.1,x.2+z)

theorem translate_eq (x y : Lift I) (z : Sheet) :
    translate y z = x ↔ y.1 = x.1 ∧ z = x.2 - y.2 := by
  cases x
  rw [translate,Prod.mk.injEq,eq_sub_iff_add_eq,add_comm z]

theorem unique_translate {x y : Lift I} (e : y.1 = x.1) :
    ∃! z, translate y z = x :=
  ⟨_,(translate_eq _ _ _).mpr ⟨e,rfl⟩,fun _ h => ((translate_eq _ _ _).mp h).2⟩

theorem translate_line (x y : ZMod n) (a b z : ℤ) :
    line.dist (coordinate x (a+z)) (coordinate y (b+z)) =
      line.dist (coordinate x a) (coordinate y b) := by
  simp only [line,coordinate,mul_add,← add_assoc,add_sub_add_right_eq_sub]

theorem translate_distance (p : I → Grid.Sites n m l) (x y : Lift I) (z : Sheet) :
    (grid p).d (translate x z) (translate y z) = (grid p).d x y := by
  simp only [Grid.d,grid,Grid.pull,lattice,Grid.box,point,translate,Prod.fst_add,
    Prod.snd_add,translate_line]

/-- The assignments considered up to simultaneous translation. -/
def base (P : Block (Lift I) A Ω) : Block I A Ω where
  pos u a := (P.pos u a).1
  diam := P.diam
  mass := P.mass

/-- The same representatives, with their common translation restored. -/
def roll (P : Block (Lift I) A Ω) : Block (Lift I) A (Ω × Sheet) where
  pos t a := translate (P.pos t.1 a) t.2
  diam t := P.diam t.1
  mass t := P.mass t.1

theorem pin_roll (P : Block (Lift I) A Ω) (α : ℝ) (a : A) (x : Lift I) (u : Ω) :
    HasSum (fun z => (roll P).pinned α a x (u,z)) ((base P).pinned α a x.1 u) := by
  refine (hasSum_ite_eq (x.2 - (P.pos u a).2) _).congr_fun fun z => ?_
  by_cases e : z = x.2 - (P.pos u a).2 <;>
    by_cases t : (P.pos u a).1 = x.1 <;>
    simp [pinned,roll,Block.bill,base,translate_eq,e,t]

theorem marked_roll (h : Marked (base P) α C) : Marked (roll P) α C := by
  intro a x
  have e := pin_roll P α a x
  have u : (fun i => ∑' z, (roll P).pinned α a x (i,z)) = (base P).pinned α a x.1 :=
    funext fun i => (e i).tsum_eq
  have b := h a x.1
  have t := (summable_prod_of_nonneg (f := (roll P).pinned α a x)
    ((roll P).pin_nonneg _ _)).mpr ⟨fun i => (e i).summable,by rw [u]; exact b.summable⟩
  exact ⟨(roll P).pin_nonneg _ _,t,t.tsum_prod.trans_le (by rw [← u] at b; exact b.bound)⟩

end Sheets

end KSVacuum.Hessian.Cover
