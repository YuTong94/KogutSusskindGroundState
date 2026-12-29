import KSVacuum.RectFamilyPaths

/-!
# Gauge fixing and splitting into free links preserve analytic families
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
variable {U : E → Edge N M T → GroupQ} (h : ∀ e, FamilyAt z (fun t => U t e))

variable {V I : Type} {t : Tree V} (L : Routing t I) {F : E → I → GroupQ}
  (u : ∀ e, FamilyAt z (fun a => F a e))

include u in
theorem oriented_family (j : t.Inside) : FamilyAt z (fun a => L.oriented (F a) j) := by
  by_cases q : L.forward j = true
  · simp only [Routing.oriented,q,ite_true]
    exact u _
  simp only [Routing.oriented,ite_eq_right q]
  exact (u _).inv

include u in
theorem gauge_family (j : V) :
    FamilyAt z (fun a => t.gauge (L.oriented (F a)) j) := by
  induction j using (measure t.d).wf.induction with
  | h j ih =>
    by_cases q : t.d j = 0
    · simp only [t.at_root _ j q]
      exact .const _
    have e (a) := t.at_step (L.oriented (F a)) ⟨j,q⟩
    simp only at e
    simp only [e]
    exact (oriented_family L u _).mul (ih _ (t.drop j q))

include u in
theorem fixed_family (i : I) : FamilyAt z (fun a => L.fixed (F a) i) :=
  ((gauge_family L u _).inv.mul (u i)).mul (gauge_family L u _)

namespace Mesh
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
include h

theorem slot_family (j : P.Slot) : FamilyAt z (fun a => (P.separate (U a)).2.1 j) := by
  by_cases q : j.2.2 = true
  · simp only [separate_eq,q,ite_true]
    exact (fixed_family P.routing h _).inv
  simp only [separate_eq,ite_eq_right q]
  exact fixed_family P.routing h _

theorem residual_family (j : P.Residual) : FamilyAt z (fun a => (P.separate (U a)).2.2 j) := by
  simp only [separate_eq]
  exact fixed_family P.routing h _

end Mesh

end KSVacuum.Haar.Forest.Rect
