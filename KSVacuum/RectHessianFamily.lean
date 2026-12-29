import KSVacuum.RectHessianSchur
import KSVacuum.RectHessianFlat

/-!
# Passing from marked derivative estimates to the manuscript's window criterion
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


def width (k : ℕ) (α c B : ℝ) :=
  2 * (⌈Hessian.radius (multiplicity k*64) (2*α) (matrixCost k α B) c⌉₊:ℝ)

theorem width_pos (k : ℕ) (α c B : ℝ) : 0 < width k α c B := by
  apply (radius_pos (multiplicity k*64) (2*α) (matrixCost k α B) c).trans_le
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

def Decays.comparison {c E : ℝ} (a : P.Decays w 2 α B F) (d : P.Decays w 3 α C F)
    (b : Curvature V w.parent) (hc : 0 < c) (hr : 0 ≤ R) (e : R ≤ w.core)
    (m : E + variationCost k α C * R ≤ c/4)
    (f : Frames P.scalarGrid (width k α c B) c E (matrix (F V) 0) P.Scalar) :
    Comparison P.scalarGrid (2*α) c (matrixCost k α B) (multiplicity k*8) 3 R
      (variationCost k α C) (matrix (F V)) P.Scalar := by
  have q : ∀ y ∈ closedBall (0 : P.Scalar → ℝ) R, ‖y‖ ≤ w.core := fun y hy =>
    (show ‖y‖ ≤ R by rwa [mem_closedBall,dist_zero_right] at hy).trans e
  have z := P.window_geometry (2*α) c (matrixCost k α B)
  exact ⟨hr,by positivity,variationCost_nonneg k p d.nonneg,z.1,
      fun _ hu => symmetric (a.smooth b (q _ hu)),
      fun _ hu _ hy => d.lipschitz p b (q _ hu) (q _ hy),fun _ hu => a.hessian p b (q _ hu),
      by positivity,hc,matrixCost_nonneg k p a.nonneg,width k α c B,multiplicity k*64,
      by positivity,z.2.1,z.2.2,E,m,f⟩

include p in
theorem Decays.family {c E : ℝ} (a : P.Decays w 2 α B F) (d : P.Decays w 3 α C F)
    (b : Curvature V w.parent) (hc : 0 < c) (hr : 0 ≤ R) (e : R ≤ w.core)
    (m : E + variationCost k α C * R ≤ c/4)
    (f : Frames P.scalarGrid (width k α c B) c E (matrix (F V) 0) P.Scalar) :
    Family P.scalarGrid (2*α) (c/2) (matrixCost k α B) (multiplicity k*8) 3 R
      (variationCost k α C) (matrix (F V)) :=
  (a.comparison p d b hc hr e m f).family

theorem matrix_sub {f g : (P.Scalar → ℝ) → ℝ}
    (a : ContDiffAt ℝ (↑(2:ℕ)) f u) (b : ContDiffAt ℝ (↑(2:ℕ)) g u) :
    matrix (fun v => f v - g v) u = matrix f u - matrix g u := by
  ext i j
  rw [Matrix.sub_apply,← Coordinates.pair,← Coordinates.pair,← Coordinates.pair]
  change entry (f - g) u ![j,i] = _
  rw [entry,iteratedFDeriv_sub_apply a b]
  rfl

theorem force_sub {f g : (P.Scalar → ℝ) → ℝ}
    (a : ContDiffAt ℝ (↑(1:ℕ)) f u) (b : ContDiffAt ℝ (↑(1:ℕ)) g u) :
    force (fun v => f v - g v) u = force f u - force g u := by
  ext i
  rw [Pi.sub_apply,← Coordinates.one,← Coordinates.one,← Coordinates.one]
  change entry (f - g) u ![i] = _
  rw [entry,iteratedFDeriv_sub_apply a b]
  rfl

end KSVacuum.Haar.Forest.Rect.Mesh
