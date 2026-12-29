import KSVacuum.RectForestMesh

/-!
# Parent choice and a uniform path-length certificate in the rectangular forest
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

namespace Mesh
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)

def backDir : Fin 3 :=
  if P.east.coord x.1 ≠ 0 then 0 else if P.north.coord x.2.1 ≠ 0 then 1 else 2

def parent : Vert N M T :=
  if P.blackCell x then x + step 0 else x - step (P.backDir x)

def link : Edge N M T :=
  if P.blackCell x then (x,0) else (P.parent x,P.backDir x)

def onBlack := P.rooted x ∧ P.blackCell x = true

def reserved (e : Edge N M T) := P.onBlack e.1 ∨ P.onBlack (tip e)

theorem link_ends :
    ((P.link x).1,tip (P.link x)) =
      if P.blackCell x then (x,P.parent x) else (P.parent x,x) := by
  cases h : P.blackCell x <;> simp [link,tip,parent,h]

variable [NeZero n] [NeZero m] [NeZero l]

omit [NeZero m] [NeZero l] in
theorem height_zero : P.height x = 0 ↔ P.rooted x := by
  have q := P.east.below x.1
  simp only [height,rooted]
  split_ifs <;> omega

theorem height_bound : P.height x ≤ 3*k + 1 := by
  have u := (P.east.limits (P.east.owner x.1)).2
  have v := (P.north.limits (P.north.owner x.2.1)).2
  have w := (P.time.limits (P.time.owner x.2.2)).2
  have a := P.east.below x.1
  have b := P.north.below x.2.1
  have c := P.time.below x.2.2
  simp only [height]
  split_ifs <;> omega

theorem height_paper : P.height x ≤ 4*(k+1) :=
  (P.height_bound x).trans (by omega)

end Mesh

end KSVacuum.Haar.Forest.Rect
