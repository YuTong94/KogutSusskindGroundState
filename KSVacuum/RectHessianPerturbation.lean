import KSVacuum.RectHessianFamily

/-!
# Quantitative Schur and force bounds for the entire nonclassical part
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
  {F H₀ : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c γ K σ z A : ℝ}
  {D : Responses g f c} {H : Entries} (s : Series.Admissible H α A) (p : 0 < α)
  (a : Assignment D γ J K) (lγ : 0 < γ) (q : Bounds w r C)

def jetConstant (w : Window k) (r : ℕ) := Classical.choose (bounds w r)
theorem jetBound (w : Window k) (r : ℕ) : Bounds w r (jetConstant w r) :=
  Classical.choose_spec (bounds w r)

def actionBound (w : Window k) (r : ℕ) (α A γ J : ℝ) :=
  totalCost k r α (jetConstant w r) A γ J

def variationBound (w : Window k) (α A γ J : ℝ) :=
  variationCost k (min α γ) (actionBound w 3 α A γ J)

def errorBound (w : Window k) (α A : ℝ) :=
  matrixCost k α (supplementCost k 2 α (jetConstant w 2) A)

def forceBound (w : Window k) (α A : ℝ) :=
  supplementCost k 1 α (jetConstant w 1) A

variable (b : Curvature V w.parent) (hu : ‖u‖ ≤ w.core) (hz : |z| ≤ 1) (e : z ≠ 0)
include s p a lγ b hu hz e

theorem force_error :
    ‖force (P.effective w D H z V) u - force (P.classical w D H 1 V) u‖ ≤
      |z| * forceBound w α A := by
  have t := (P.perturbation_decay (D := D) s p (jetBound w 1) hz e).force p b hu
  rw [force_sub ((P.effective_decay s p a lγ (jetBound w 1) hz e).smooth b hu)
    ((P.classical_decay s p a lγ (jetBound w 1) (σ := 1) (by simp)).smooth b hu)] at t
  exact t

theorem matrix_error :
    P.scalarGrid.Bound (2*α) (|z| * errorBound w α A)
      (matrix (P.effective w D H z V) u - matrix (P.classical w D H 1 V) u) := by
  have t := (P.perturbation_decay (D := D) s p (jetBound w 2) hz e).hessian p b hu
  rw [matrix_sub ((P.effective_decay s p a lγ (jetBound w 2) hz e).smooth b hu)
    ((P.classical_decay s p a lγ (jetBound w 2) (σ := 1) (by simp)).smooth b hu)] at t
  unfold matrixCost at t
  rw [mul_assoc] at t
  exact t

end KSVacuum.Haar.Forest.Rect.Mesh
