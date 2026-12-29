import KSVacuum.RectHessianGrid

/-!
# Free colour triples as the scalar variables of the product cube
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
open Atlas.ArrayChart Metric

def bundle : (P.Scalar → ℝ) →L[ℝ] (P.Residual → Color) :=
  ContinuousLinearMap.pi fun e => ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (e,i)

theorem bundle_at (u : P.Scalar → ℝ) (e : P.Residual) (i : Fin 3) :
    P.bundle u e i = u (e,i) := rfl

theorem bundle_norm (u : P.Scalar → ℝ) : ‖P.bundle u‖ = ‖u‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun e =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => norm_le_pi_norm u (e,i)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  exact (norm_le_pi_norm (P.bundle u i.1) i.2).trans (norm_le_pi_norm (P.bundle u) i.1)

theorem bundle_mass (u : P.Scalar → ℝ) :
    Linearized.euclidean P (P.bundle u) = ∑ i, (u i)^2 := by
  rw [Fintype.sum_prod_type]
  rfl

theorem bundle_cube (w : Window k) {R : ℝ} (p : R < w.free) {u : P.Scalar → ℝ}
    (h : u ∈ closedBall 0 R) : P.bundle u ∈ coords w.free P.Residual := by
  rw [mem_closedBall,dist_zero_right] at h
  exact (mem_coords _).mpr fun e => (norm_le_pi_norm _ _).trans_lt
    ((P.bundle_norm _).trans_lt (h.trans_lt p))

end KSVacuum.Haar.Forest.Rect.Mesh
