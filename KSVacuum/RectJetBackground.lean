import KSVacuum.RectJetForest
import KSVacuum.RectFiberRange

/-!
# Rates for the pivot and the nonreserved links in every star
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {k n m l r N M T : ℕ} {C D K : ℝ}
    {U : E → Edge N M T → GroupQ} (h : ∀ e, AtLink r u (fun t => U t e) D)
    (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
    (P : Mesh k N M T n m l) (v : Vert n m l) (p : Port)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open StarBlock Atlas.ArrayChart
variable {B : E → Edge n m l → GroupQ} (hb : ∀ e, AtLink r u (fun t => B t e) D)
    {y : E → P.Residual → Color} (hy : ∀ e, AtLink r u (fun t => rotate (y t e)) D)
    (s : P.Star) (j : Fin 6) (q : Sample k) (w : Mesh.Window k)

def freeRate (k : ℕ) (D : ℝ) := D + fixedRate k * D

theorem freeRate_nonneg (k : ℕ) (b : 0 ≤ D) : 0 ≤ freeRate k D :=
  add_nonneg b (mul_nonneg (fixedRate_pos _).le b)

include hb

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem reference_rate (e : Edge N M T) : AtLink r u (fun t => P.reference (B t) e) D := by
  by_cases a : P.Crosses e.1 e.2
  · simp only [Mesh.reference,a,ite_true]
    exact hb _
  simp only [Mesh.reference,ite_eq_right a]
  exact .const _ (hb (0,0)).scale

theorem pivot_rate (a : P.Slot) :
    AtLink r u (fun t => P.pivot (B t) a) (fixedRate k * D) := by
  by_cases q : a.2.2 = true
  · simp only [Mesh.pivot,Mesh.separate_eq,q,ite_true]
    exact (fixed_local (reference_rate P hb) P _).inv
  simp only [Mesh.pivot,Mesh.separate_eq,ite_eq_right q]
  exact fixed_local (reference_rate P hb) P _

theorem origin_rate (e : P.Residual) :
    AtLink r u (fun t => P.origin (B t) e) (fixedRate k * D) := by
  simp only [Mesh.origin,Mesh.separate_eq]
  exact fixed_local (reference_rate P hb) P _

include hy

theorem put_rate (e : P.Residual) :
    AtLink r u (fun t => put (P.origin (B t)) (y t) e) (freeRate k D) :=
  (hy e).mul (origin_rate P hb e)

theorem background_rate (e : Edge N M T) :
    AtLink r u (fun t => P.background (put (P.origin (B t)) (y t)) e) (freeRate k D) := by
  have w := freeRate_nonneg k (hb (0,0)).scale
  by_cases a : P.routing.used e
  · simp only [Mesh.background,dite_eq_left a]
    exact .const _ w
  simp only [Mesh.background,dite_eq_right a]
  by_cases b : Chosen P.starLink ⟨e,a⟩
  · simp only [dite_eq_left b]
    exact .const _ w
  simp only [dite_eq_right b]
  exact put_rate P hb hy _

end KSVacuum.Haar.Forest.Rect.Jets
