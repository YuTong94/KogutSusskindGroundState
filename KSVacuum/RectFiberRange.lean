import KSVacuum.RectFiberLinks

/-!
# Finite-range reconstruction and support compression in parent-cell units
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable {B C : Edge n m l → GroupQ} {y y' : P.Residual → Color} {v : Vert n m l}
  {R W : P.Residual → GroupQ} (L : Patch k) (w : Window k)
open Atlas.ArrayChart

theorem fields_local (e : Edge N M T)
    (h : Agree (P.parentCell e.1) 9 B C) (a : P.Same (P.parentCell e.1) 5 y y') :
    P.fields w B y e = P.fields w C y' e := by
  by_cases b : P.routing.used e
  · rw [P.fields_tree w _ b,P.fields_tree w _ b]
  by_cases u : P.reserved e
  · obtain ⟨⟨s,p⟩,rfl⟩ := (P.child_range _).mpr u
    have r := (P.child_near (s,p)).symm
    have q := P.restored_local s w.star p (h.move r le_rfl) (P.same_move a r le_rfl)
    simp only [fields_pivot,q]
  let f : P.Residual := ⟨⟨e,b⟩,mt (P.starLink_iff _).mp u⟩
  have q : P.origin B f = P.origin C f := P.origin_local f (h.mono (by decide))
  have r : y f = y' f := a f (.refl _)
  change P.fields w B y f.val.val = P.fields w C y' f.val.val
  rw [fields_free,fields_free,q,r]

theorem fields_around {x : Vert N M T}
    (h : Agree (P.parentCell x) (r/k+10) B C)
    (a : P.Same (P.parentCell x) (r/k+6) y y') :
    Agree x r (P.fields w B y) (P.fields w C y') := by
  intro e u
  have b := P.contract u
  exact P.fields_local w e (h.move b (by omega)) (P.same_move a b (by omega))

theorem jacobi_factors :
    P.jacobi w.star P.pivot P.origin (B,y) =
    (∏ s, factorOn w.star (P.parameters s B y)) * ∏ e, freeFactor (y e) := rfl

end KSVacuum.Haar.Forest.Rect.Mesh
