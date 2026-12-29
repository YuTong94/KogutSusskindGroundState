import KSVacuum.RectFiberStarRange

/-!
# The three exact link formulas in the reconstructed forest gauge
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

theorem fields_separate :
    P.separate (P.fields w B y) = (1,P.restored B (P.pivot B)
      (put (P.origin B) y) w.star,put (P.origin B) y) :=
  P.fiber_separate 1 w.star P.pivot P.origin (B,y)

theorem fields_fixed : P.routing.fixed (P.fields w B y) = P.fields w B y := by
  have q := P.fields_separate (B := B) (y := y) w
  rw [separate_eq] at q
  have h := congrArg Prod.fst q
  have e (x) : P.forest.gauge (P.routing.oriented (P.fields w B y)) x = 1 := by
    by_cases t : P.forest.d x = 0
    · exact P.forest.at_root _ _ t
    exact congrFun h ⟨x,t⟩
  funext i
  simp only [Routing.fixed,e,inv_one,one_mul,mul_one]

theorem fields_tree (e : Edge N M T) (h : P.routing.used e) : P.fields w B y e = 1 := by
  obtain ⟨i,rfl⟩ := h
  rw [← P.fields_fixed w]
  exact P.routing.identity _ _

theorem fields_free (e : P.Residual) :
    P.fields w B y e.val.val = rotate (y e) * P.origin B e := by
  have q := P.fields_separate (B := B) (y := y) w
  rw [separate_eq,fields_fixed] at q
  exact congrFun (congrArg (fun r => r.2.2) q) e

theorem fields_pivot (a : P.Slot) :
    P.fields w B y (P.childEdge a) =
      let z := P.restored B (P.pivot B) (put (P.origin B) y) w.star a
      if a.2.2 then z⁻¹ else z := by
  have q := P.fields_separate (B := B) (y := y) w
  rw [separate_eq,fields_fixed] at q
  have e := congrFun (congrArg (fun r => r.2.1) q) a
  dsimp only at e ⊢
  rw [← e]
  by_cases h : a.2.2 = true <;> simp [h]

end KSVacuum.Haar.Forest.Rect.Mesh
