import KSVacuum.RectFiberCoverageRadius

/-!
# Exact restoration from the logarithms on the two types of off-forest edges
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

theorem residual_in (h : w.Small δ) (c : Curvature U δ) :
    P.residualLog U ∈ coords w.free P.Residual :=
  fun a _ => mem_ball_zero_iff.mpr ((P.free_log c a).trans_lt h.residual)

theorem residual_put (h : gaugeCost k * δ < Chart.width/4) (c : Curvature U δ) :
    put (P.origin (P.block U)) (P.residualLog U) = (P.separate U).2.2 := by
  funext a
  exact angle_recovers ((P.origin_gap c a).trans_lt h)

theorem pivot_column : column j (P.pivotLog U s) =
    angle ((P.separate U).2.1 (s,ports j) * (P.pivot (P.block U) (s,ports j))⁻¹) := rfl

theorem pivot_put (h : gaugeCost k * δ < Chart.width/4) (c : Curvature U δ) :
    P.perturbed (P.pivot (P.block U)) (P.pivotLog U) = (P.separate U).2.1 := by
  funext a
  rw [perturbed,pivot_column,Equiv.apply_symm_apply,Prod.mk.eta]
  exact angle_recovers ((P.pivot_gap c a).trans_lt h)

theorem rebuild (h : gaugeCost k * δ < Chart.width/4) (c : Curvature U δ) :
    P.assemble (P.pivot (P.block U)) (P.pivotLog U) (P.separate U).2.2 (P.separate U).1 = U := by
  rw [assemble,P.pivot_put h c,Prod.mk.eta,Equiv.symm_apply_apply]

theorem regular_near (h : w.Small δ) (c : Curvature U δ)
    (b : Curvature (P.block U) w.parent) :
    P.Nearby (P.block U) (P.pivot (P.block U)) (P.separate U).2.2 w.star := by
  have e := P.reference_near (P.block U) w.star w.box.pos.le
    (P.residual_in w h c) b w.enough
  rwa [P.residual_put h.distance c] at e

end KSVacuum.Haar.Forest.Rect.Mesh
