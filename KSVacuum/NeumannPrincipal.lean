import KSVacuum.NeumannJoin
import KSVacuum.NeumannSmall

/-!
# Curvature, localization and volume growth on every principal submatrix
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

open Hessian Cube.Matrix

def subgrid (G : Hessian.Grid I) : Hessian.Grid (Subtype p) where
  dist i j := G.dist i.val j.val
  self i := G.self i.val
  sym i j := G.sym i.val j.val
  triangle i j k := G.triangle i.val j.val k.val

variable [Fintype I] {c α M V : ℝ} {k : ℕ} {G : Hessian.Grid I}

theorem growth_subgrid (h : G.Growth V k) : (subgrid p G).Growth V k := by
  intro i n
  refine le_trans ?_ (h i.val n)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun j : Subtype p => j.val) _ Subtype.val_injective.injOn
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩

theorem principal_lower {H : I → I → ℝ} (h : Lower H c) :
    Lower (fun i j : Subtype p => H i.val j.val) c := by
  intro x
  have e := h (join p x 0)
  have a (i : Subtype p) : act H (join p x 0) i.val =
      act (fun i j : Subtype p => H i.val j.val) x i := by
    rw [act, ← Fintype.sum_subtype_add_sum_subtype p]
    simp [act]
  rw [← Fintype.sum_subtype_add_sum_subtype p,
    ← Fintype.sum_subtype_add_sum_subtype p (fun i => join p x 0 i * act H (join p x 0) i)] at e
  simpa [a] using e

theorem principal_rows {H : Mat I} (h : G.Rows α M H) :
    (subgrid p G).Rows α M (_root_.Matrix.of (fun i j : Subtype p => H i.val j.val)) := by
  intro i
  apply le_trans _ (h i.val)
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (abs_nonneg _))

theorem principal {H : Mat I} (h : Localized G α c M H) :
    Localized (subgrid p G) α c M (_root_.Matrix.of (fun i j : Subtype p => H i.val j.val)) :=
  ⟨h.exponent, h.gap, h.size, ⟨principal_rows p (H := H) h.localize.1,
    principal_rows p (H := H.transpose) h.localize.2⟩,
    principal_lower p (H := H) h.positive⟩

abbrev freeGrid (p : I → Prop) (G : Hessian.Grid I) := subgrid (fun i => ¬p i) G

variable [DecidableEq I] {B : Box I} {P : Potential I}

theorem Regular.pinned (h : Regular B P G α c M) {x : Pins p → ℝ}
    (hx : x ∈ (B.part p).carrier) :
    Regular (B.rest p) (P.pinned p x) (freeGrid p G) α c M := by
  intro y hy
  exact principal (fun i => ¬p i) (h (join p x y) (join_mem p x y hx hy))

/-- Every choice of pins in the domain uses the same numerical threshold. -/
theorem Regular.pinned_cube (h : Regular B P G α c M) (growth : G.Growth V k)
    {x : Pins p → ℝ} (hx : x ∈ (B.part p).carrier)
    {m : Free p → ℝ} (hm : m ∈ (B.rest p).carrier) (hz : ∀ i, (P.pinned p x).A i m = 0)
    {a r : ℝ} (hv : 0 ≤ V) (ha : 0 < a) (hr : 0 < r) (small : Small α c M V k a r) :
    exp (-4 * (Fintype.card (Free p) : ℝ) * Scales.tail (c*a^2/8) r) ≤
      ((B.rest p).law (r⁻¹ • (P.pinned p x).U)).real {y | ‖y - m‖ ≤ Cube.width a r} := by
  rw [← window_norm _ (show 0 ≤ Cube.width a r from mul_nonneg ha.le (rpow_nonneg hr.le _))]
  exact (h.pinned p hx).cube hm hz (growth_subgrid _ growth) hv ha hr small

end KSVacuum.Neumann
