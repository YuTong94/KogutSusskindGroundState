import KSVacuum.RectFiberRestoration

/-!
# All sufficiently small-curvature preimages belong to the unique local branch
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
variable (L : Patch k)
open Atlas.ArrayChart
variable {δ d ε : ℝ} {y : P.Residual → Color}
open scoped ENNReal
open Set
variable (w : Window k) {φ : (Edge N M T → GroupQ) → ℝ≥0∞}
variable {U : Edge N M T → GroupQ}

theorem regular_reconstruct (h : w.Small δ) (c : Curvature U δ)
    (b : Curvature (P.block U) w.parent) :
    P.reconstruct (P.block U) (P.pivot (P.block U)) (P.separate U).2.2 (P.separate U).1
      w.star = U := by
  have a := P.rebuild h.distance c
  exact (P.recovers _ _ (P.pivotLog U) _ _ _ (P.regular_near w h c b)
    (fun s => (P.pivot_log s c).trans h.pivot.le) (congrArg P.block a)).trans a

theorem reference_fiber (y : P.Residual → Color) :
    P.fiber H w.star P.pivot P.origin (B,y) =
      P.reconstruct B (P.pivot B) (put (P.origin B) y) H w.star := rfl

theorem preimage (h : w.Small δ) (c : Curvature U δ)
    (b : Curvature (P.block U) w.parent) : U ∈ P.sheet w := by
  rw [sheet,branch_mem]
  refine ⟨(P.separate U).1,(P.block U,P.residualLog U),⟨b,P.residual_in w h c⟩,?_⟩
  rw [reference_fiber,P.residual_put h.distance c]
  exact P.regular_reconstruct w h c b

theorem covered : regular N M T w.child ⊆ P.sheet w := by
  intro U c
  exact P.preimage w w.small c ((P.block_curvature c).mono w.coarsen.le)

theorem all_regular (c : Curvature U w.child) :
    (P.inverseData P.origin U).2 ∈ P.domain w ∧
    P.fiber (P.inverseData P.origin U).1 w.star P.pivot P.origin
      (P.inverseData P.origin U).2 = U :=
  P.sheet_forward w (P.covered w c)

end KSVacuum.Haar.Forest.Rect.Mesh
