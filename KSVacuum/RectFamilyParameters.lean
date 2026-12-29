import KSVacuum.RectFamilyForest

/-!
# Analytic dependence of the six nonlinear equations on the parent and free families
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
  (v : Vert n m l) (p : Port)
open StarBlock Atlas.ArrayChart
namespace Mesh
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {B : E → Edge n m l → GroupQ} (hb : ∀ e, FamilyAt z (fun t => B t e))
  {y : E → P.Residual → Color} (hy : ∀ e, ContDiffAt ℝ ω (fun t => y t e) z)
  (s : P.Star) (j : Fin 6) (q : Sample k) (w : Window k)

include hb

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem reference_family (e : Edge N M T) : FamilyAt z (fun t => P.reference (B t) e) := by
  by_cases a : P.Crosses e.1 e.2
  · simp only [reference,a,ite_true]
    exact hb _
  simp only [reference,ite_eq_right a]
  exact .const _

theorem origin_family (e : P.Residual) : FamilyAt z (fun t => P.origin (B t) e) :=
  P.residual_family (P.reference_family hb) e

theorem pivot_family (e : P.Slot) : FamilyAt z (fun t => P.pivot (B t) e) :=
  P.slot_family (P.reference_family hb) e

include hy

theorem put_family (e : P.Residual) : FamilyAt z (fun t => put (P.origin (B t)) (y t) e) :=
  (FamilyAt.rotation (hy _)).mul (P.origin_family hb e)

theorem background_family (e : Edge N M T) :
    FamilyAt z (fun t => P.background (put (P.origin (B t)) (y t)) e) := by
  by_cases a : P.routing.used e
  · simp only [background,dite_eq_left a]
    exact .const _
  simp only [background,dite_eq_right a]
  by_cases b : Chosen P.starLink ⟨e,a⟩
  · simp only [dite_eq_left b]
    exact .const _
  simp only [dite_eq_right b]
  exact P.put_family hb hy _

theorem tail_family :
    FamilyAt z (fun t => P.tail s j q (put (P.origin (B t)) (y t))) :=
  P.word_family _ _ _ _ (P.background_family hb hy)

theorem parameters_family : ContDiffAt ℝ ω (fun t => P.parameters s (B t) (y t)) z := by
  apply contDiffAt_pi.mpr
  intro j
  apply contDiffAt_pi.mpr
  intro q
  exact ((P.pivot_family hb (s,ports (input j q))).mul (P.tail_family hb hy s j q)).mul
    (outgoing_family s.val (ports j) hb).inv

end Mesh

end KSVacuum.Haar.Forest.Rect
