import KSVacuum.RectFamilyParameters

/-!
# Real-analytic dependence of the implicit solution and the reconstructed child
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
variable (d₀ : (B z,y z) ∈ P.domain w)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include d₀ in
theorem parameters_bound : ‖P.parameters s (B z) (y z) - 1‖ ≤ w.star.free :=
  P.reference_near (B z) w.star w.box.pos.le d₀.2 d₀.1 w.enough s

include hb hy d₀

theorem solves_family : ContDiffAt ℝ ω
    (fun t => P.solves (B t) (P.pivot (B t)) (put (P.origin (B t)) (y t)) w.star s) z :=
  (w.star.smooth _ (P.parameters_bound s w d₀)).comp z (P.parameters_family hb hy s)

theorem restored_family (a : P.Slot) : FamilyAt z (fun t =>
    P.restored (B t) (P.pivot (B t)) (put (P.origin (B t)) (y t)) w.star a) := by
  have h := (column (ports.symm a.2)).contDiff.contDiffAt.comp z
    (P.solves_family hb hy a.1 w d₀)
  exact (FamilyAt.rotation h).mul (P.pivot_family hb a)

theorem fields_family (e : Edge N M T) :
    FamilyAt z (fun t => P.fields w (B t) (y t) e) := by
  by_cases b : P.routing.used e
  · simp only [P.fields_tree w e b]
    exact .const _
  by_cases a : P.reserved e
  · obtain ⟨l,rfl⟩ := (P.child_range e).mpr a
    by_cases q : l.2.2 = true
    · simp only [fields_pivot,q,ite_true]
      exact (P.restored_family hb hy w d₀ l).inv
    simp only [fields_pivot,ite_eq_right q]
    exact P.restored_family hb hy w d₀ l
  let f : P.Residual := ⟨⟨e,b⟩,mt (P.starLink_iff _).mp a⟩
  change FamilyAt z (fun t => P.fields w (B t) (y t) f.val.val)
  simp only [fields_free]
  exact P.put_family hb hy f

end Mesh

end KSVacuum.Haar.Forest.Rect
