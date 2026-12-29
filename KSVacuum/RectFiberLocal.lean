import KSVacuum.RectFiberRegularIntegral
import KSVacuum.RectLocalReference

/-!
# Dependence on parent and residual variables of the background at one star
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

def Same {G : Type} (v : Vert n m l) (r : ℕ) (f g : P.Residual → G) :=
  ∀ e, Near r v (P.address e) → f e = g e

theorem same_center {G : Type} {f g : P.Residual → G}
    (h : P.Same v r f g) (e : P.Residual) (q : v = P.address e) : f e = g e :=
  h _ (q ▸ Near.refl _)

theorem same_move {G : Type} {f g : P.Residual → G} {t u : ℕ} {x : Vert n m l}
    (h : P.Same v r f g) (a : Near t v x) (b : t+u ≤ r) :
    P.Same x u f g := fun e q => h e (a.join q b)

theorem pivot_local (h : Agree s.val 5 B C) (p : Port) :
    P.pivot B (s,p) = P.pivot C (s,p) := by
  have q := P.fixed_reference (P.childEdge (s,p)) (h.move (P.child_near (s,p)) le_rfl)
  simp only [pivot,separate_eq,q]

theorem origin_local (e : P.Residual) (h : Agree (P.address e) 4 B C) :
    P.origin B e = P.origin C e := by
  simp only [origin,separate_eq,P.fixed_reference e.val.val h]

theorem put_local (h : Agree v (r+4) B C) (a : P.Same v r y y') :
    P.Same v r (put (P.origin B) y) (put (P.origin C) y') := by
  intro e q
  rw [put,put,a _ q,P.origin_local e (h.move q le_rfl)]

theorem background_local (a : P.Same s.val 4 R W) :
    Agree (P.anchor s.val) (3*k+1) (P.background R) (P.background W) := by
  intro e q
  have g := P.compress q (t := 4) (by have := P.east.large; omega)
  rw [cell_anchor] at g
  unfold background
  split
  · rfl
  split
  · rfl
  exact a _ g

theorem tail_local (a : P.Same s.val 4 R W) : P.tail s j z R = P.tail s j z W :=
  P.word_local _ _ (P.background_local s a) (shift_support z.1) (shift_support z.2)

end KSVacuum.Haar.Forest.Rect.Mesh
