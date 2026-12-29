import KSVacuum.RectForceMinimum
import KSVacuum.HessianChartCompare

/-!
# Forces at displaced sites with arbitrary exterior holonomy
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
variable {P} {c L M₀ ε η : ℝ} {S : ℕ} {i : P.Scalar}
  (b : Curvature V w.parent) (a : Curvature W w.parent)
  (p : 0 < α) (hu : ‖u‖ ≤ w.core)
  (o : Agree (P.location i) S V W)
  (d : P.Decays w 1 α B F) (s : P.Stable w 1 α C F)

include b a p hu o d in
theorem Decays.shift_exterior (e : 0 ≤ η) (l : η ≤ α) (j : P.Scalar) :
    |Coordinates.force (F V) u j - Coordinates.force (F W) u j| ≤
      2 * B * Real.exp (-η*S) * Real.exp (η * P.scalarGrid.d i j) := by
  rw [mul_assoc,← Real.exp_add]
  by_cases h : P.scalarGrid.dist i j ≤ S
  · have near := o.move ((P.scalar_iff i j).mp le_rfl)
      (R := S-P.scalarGrid.dist i j) (by omega)
    rw [← Coordinates.one,← Coordinates.one (f := F W)]
    refine (d.exterior b a hu ![j] 0 _ near).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) d.nonneg)
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_sub h,Hessian.Grid.d]
    have t := mul_nonpos_of_nonpos_of_nonneg (show -(4*α) ≤ 0 by linarith)
      (show 0 ≤ (diameter P.scalarGrid ![j] : ℝ) by positivity)
    have s := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (Nat.cast_le.mpr h))
    linarith
  · have u₁ := (norm_le_pi_norm _ j).trans (d.force p b hu)
    have u₂ := (norm_le_pi_norm _ j).trans (d.force p a hu)
    rw [Real.norm_eq_abs] at u₁ u₂
    refine (abs_sub _ _).trans ((add_le_add u₁ u₂).trans ?_)
    rw [← two_mul]
    apply le_mul_of_one_le_right (mul_nonneg (by norm_num) d.nonneg)
    apply Real.one_le_exp
    have h' : (S : ℝ) ≤ P.scalarGrid.d i j := Nat.cast_le.mpr (le_of_not_ge h)
    linarith [mul_le_mul_of_nonneg_left h' e]

end KSVacuum.Haar.Forest.Rect.Mesh
