import KSVacuum.RectHessianPerturbation

/-!
# A comparison frame for the corrected action at the identity parent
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

def constantFrame {A H : Mat P.Scalar} {g E : ℝ} (U : ℝ) (t : Lower A g)
    (m : Schur (H-A) E) : Frames P.scalarGrid U g E H P.Scalar where
  frame := fun _ x => x
  flat := fun _ => A
  perturb := fun _ => H-A
  lower := fun _ => t
  error := fun _ => m
  orthogonal := fun _ _ => rfl
  local_form := by
    intro i y _
    simp only [Cube.Matrix.act,Matrix.sub_apply,sub_mul,sum_sub_distrib,mul_sub]
    ring

omit [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] in
theorem trivial_regular (w : Window k) :
    Curvature (1 : Edge n m l → GroupQ) w.parent :=
  (trivial n m l).mono w.parent_pos.le

variable {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
  (hz : |z| ≤ 1) (e : z ≠ 0)
include s p lγ cells hz e

theorem corrected_force (w : Window k) :
    ‖force (P.effective w D H z 1) 0‖ ≤ |z| * forceBound w α A := by
  have t := P.force_error s p cells lγ (trivial_regular w) (u := 0)
    (by simpa using w.core_pos.le) hz e
  rwa [P.flat_force s p lγ w cells 1,sub_zero] at t

include q₁ q₂ grid hc bB

def trivialFrames (w : Window k) (U : ℝ) :
    Frames P.scalarGrid U (2*Linearized.gapConstant k B) (|z| * errorBound w α A)
      (matrix (P.effective w D H z 1) 0) P.Scalar :=
  P.constantFrame U (P.flat_lower s p lγ w q₁ q₂ grid hc cells bB 1)
    (Coordinates.unweight (show 0 ≤ 2*α by positivity)
      (P.matrix_error s p cells lγ (trivial_regular w) (u := 0)
        (by simpa using w.core_pos.le) hz e))

theorem corrected_family (w : Window k) (hr : 0 ≤ R) (h : R ≤ w.core)
    (small : |z| * errorBound w α A + variationBound w α A γ J * R ≤
      2*Linearized.gapConstant k B/4) :
    Family P.scalarGrid (2*min α γ) (Linearized.gapConstant k B)
      (matrixCost k (min α γ) (actionBound w 2 α A γ J)) (multiplicity k*8) 3 R
      (variationBound w α A γ J) (matrix (P.effective w D H z 1)) := by
  have t := (P.effective_decay s p cells lγ (jetBound w 2) hz e).family (lt_min p lγ)
    (P.effective_decay s p cells lγ (jetBound w 3) hz e) (trivial_regular w)
    (mul_pos (by norm_num) (Linearized.gapConstant_pos k bB)) hr h small
    (P.trivialFrames s p lγ q₁ q₂ grid hc cells bB hz e w _)
  rw [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at t
  exact t

end KSVacuum.Haar.Forest.Rect.Mesh
