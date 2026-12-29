import KSVacuum.RectHessianEffective
import KSVacuum.HessianChartSchur

/-!
# Uniform force, Hessian and Lipschitz estimates in the actual cube coordinates
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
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
variable {P} (h : P.Decays w r α B F)
  (g : P.Decays w r α C H) (p : 0 < α)

variable (b : Curvature V w.parent) (hu : ‖u‖ ≤ w.core)
  {y : P.Scalar → ℝ} (hy : ‖y‖ ≤ w.core)

def matrixCost (k : ℕ) (α B : ℝ) := B * price (multiplicity k*8) (4*α) 3

def variationCost (k : ℕ) (α B : ℝ) :=
  lipschitzCost (multiplicity k*8) α B 3

theorem matrixCost_nonneg (k : ℕ) (p : 0 < α) (c : 0 ≤ B) : 0 ≤ matrixCost k α B :=
  mul_nonneg c (price_nonneg (by positivity) (by positivity) _)

theorem variationCost_nonneg (k : ℕ) (p : 0 < α) (c : 0 ≤ B) : 0 ≤ variationCost k α B :=
  mul_nonneg (matrixCost_nonneg k p c) (price_nonneg (by positivity) (by positivity) _)

include p b hu

theorem Decays.force (d : P.Decays w 1 α B F) :
    ‖force (F V) u‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg d.nonneg).mpr
  intro i
  rw [Real.norm_eq_abs,← Coordinates.one]
  apply (d.bound b hu _).trans
  exact mul_le_of_le_one_right d.nonneg (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

theorem Decays.hessian (d : P.Decays w 2 α B F) :
    P.scalarGrid.Bound (2*α) (matrixCost k α B) (matrix (F V) u) :=
  Coordinates.hessian _ (P.volume 0).2 (by positivity) p d.nonneg (d.bound b hu)

include hy in
theorem Decays.variation (d : P.Decays w 3 α B F) :
    P.scalarGrid.Bound α (variationCost k α B * ‖u-y‖) (matrix (F V) u - matrix (F V) y) := by
  have h (x : P.Scalar → ℝ) : x ∈ closedBall 0 w.core ↔ ‖x‖ ≤ w.core := by
    rw [mem_closedBall,dist_zero_right]
  exact Coordinates.lipschitz _ (P.volume 0).2 (by positivity) p d.nonneg
    (convex_closedBall (0 : P.Scalar → ℝ) w.core)
    (fun x e => d.smooth b ((h x).mp e)) (fun x e => d.bound b ((h x).mp e))
    ((h _).mpr hu) ((h _).mpr hy)

include hy in
theorem Decays.lipschitz (d : P.Decays w 3 α B F) :
    Schur (matrix (F V) u - matrix (F V) y) (variationCost k α B * ‖u-y‖) :=
  Coordinates.unweight p.le (d.variation p b hu hy)

end KSVacuum.Haar.Forest.Rect.Mesh
