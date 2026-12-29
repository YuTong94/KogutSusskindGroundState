import KSVacuum.RectHessianDistance
import KSVacuum.RectHessianCoordinates
import KSVacuum.RectJetBudget
import KSVacuum.HessianChartEntry
import KSVacuum.RectTensorSplit

/-!
# A common free cube with fully controlled link derivatives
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

def Window.core (w : Window k) := min 1 (w.free/2)

theorem Window.core_pos (w : Window k) : 0 < w.core :=
  lt_min zero_lt_one (half_pos w.box.pos)

theorem Window.core_lt (w : Window k) : w.core < w.free :=
  (min_le_right _ _).trans_lt (half_lt_self w.box.pos)

variable {d : ℕ} {α C J R : ℝ} {A : Coefficient d}
  (w : Window k) (q : Bounds w r C)
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  (b : Curvature V w.parent) (h : ‖u‖ ≤ w.core)
  (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J)
include h

theorem in_cube : P.bundle u ∈ coords w.free P.Residual :=
  P.bundle_cube w w.core_lt (by rwa [mem_closedBall,dist_zero_right])

theorem component_core (e : P.Residual) : ‖P.bundle u e‖ ≤ w.core :=
  (norm_le_pi_norm (P.bundle u) e).trans ((P.bundle_norm u).trans_le h)

theorem bundle_at_rate (e : P.Residual) (r : ℕ) :
    At r u (fun y => P.bundle y e) 1 1 := by
  let f : (P.Scalar → ℝ) →L[ℝ] Color := (ContinuousLinearMap.proj e).comp P.bundle
  have t : ‖f‖ ≤ 1 := f.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]
    exact (norm_le_pi_norm (P.bundle y) e).trans_eq (P.bundle_norm y)
  exact at_linear f t ((P.component_core w h e).trans (min_le_left _ _))

include q

theorem single_rate (e : P.Residual) :
    At r u (fun y => singleLog (P.bundle y e)) (r.factorial*C) 1 := by
  exact q.density.compose (P.bundle_at_rate w h e r) (by
    rw [mem_closedBall,dist_zero_right]
    exact (P.component_core w h e).trans (min_le_right _ _))

theorem bundled_rotation (e : P.Residual) :
    AtLink r u (fun y => rotate (P.bundle y e)) (prefactor r C) :=
  rotation_rate w q (P.bundle_at_rate w h e r)

end KSVacuum.Haar.Forest.Rect.Mesh
