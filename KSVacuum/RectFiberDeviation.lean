import KSVacuum.RectFiberDisintegration
import KSVacuum.RectFillFixed
import KSVacuum.RectFillLog

/-!
# Uniform error of the free and reserved coordinates of a child field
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

theorem pivot_gap (c : Curvature U δ) (a : P.Slot) :
    dist ((P.separate U).2.1 a) (P.pivot (P.block U) a) ≤ gaugeCost k * δ := by
  simp only [pivot,separate_eq]
  split
  · rw [reverse_dist]
    exact P.fixed_close c _
  exact P.fixed_close c _

theorem origin_gap (c : Curvature U δ) (a : P.Residual) :
    dist ((P.separate U).2.2 a) (P.origin (P.block U) a) ≤ gaugeCost k * δ := by
  simp only [origin,separate_eq]
  exact P.fixed_close c _

def residualLog (U : Edge N M T → GroupQ) :=
  read (P.origin (P.block U)) (P.separate U).2.2

def pivotLog (U : Edge N M T → GroupQ) (s : P.Star) : Angles := fun i j =>
  angle ((P.separate U).2.1 (s,ports j) * (P.pivot (P.block U) (s,ports j))⁻¹) i

def angleCost (k : ℕ) := logCost * gaugeCost k

theorem angleCost_pos (k : ℕ) : 0 < angleCost k := mul_pos logCost_pos (gaugeCost_pos k)

theorem free_log (c : Curvature U δ) (a : P.Residual) :
    ‖P.residualLog U a‖ ≤ angleCost k * δ := by
  rw [angleCost,mul_assoc]
  exact (angle_bound _ _).trans (mul_le_mul_of_nonneg_left (P.origin_gap c a) logCost_pos.le)

theorem pivot_log (c : Curvature U δ) :
    ‖P.pivotLog U s‖ ≤ angleCost k * δ := by
  have q := mul_nonneg (angleCost_pos k).le c.nonneg
  apply (pi_norm_le_iff_of_nonneg q).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg q).mpr
  intro j
  have h := (angle_bound _ _).trans (mul_le_mul_of_nonneg_left
    (P.pivot_gap c (s,ports j)) logCost_pos.le)
  rw [angleCost,mul_assoc]
  exact (norm_le_pi_norm _ i).trans h

end KSVacuum.Haar.Forest.Rect.Mesh
