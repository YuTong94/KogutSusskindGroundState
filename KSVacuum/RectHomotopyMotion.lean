import KSVacuum.RectHomotopyCells
import KSVacuum.RectLiftTangent
import KSVacuum.RectForceLinks

/-!
# Uniform curvature along the stationary homotopy near identity
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
open Real
open Jets
variable {ε C C₀ D₀ : ℝ}

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
open MinimumPath
open Linearized
variable (Z : Edge n m l → Color) (h : ℝ)

def pathCost (w : Window k) (α A γ J B : ℝ) (Z : Edge n m l → Color) :=
  4 * (|stationaryRate w α A γ J B 1| * ‖Z‖)

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ

theorem path_curvature (small : ‖h • Z‖ ≤ chartRadius w α A γ J B) :
    Curvature (P.saddleField w α A γ J B D G σ (exponential Z h))
      (pathCost w α A γ J B Z * |h|) := by
  let R := chartRadius w α A γ J B
  let C := stationaryRate w α A γ J B 1
  have a (e : Edge N M T) :
      dist (P.saddleField w α A γ J B D G σ (exponential Z h) e) 1 ≤ |C| * ‖h • Z‖ := by
    let F (X : Edge n m l → Color) := P.saddleField w α A γ J B D G σ (shiftedParent 1 X) e
    have hdist : dist (F (h • Z)) (F 0) ≤ C*‖h • Z - 0‖ := by
      refine link_motion (convex_closedBall 0 R) (mem_closedBall_zero_iff.mpr small)
        (mem_closedBall_self (chartRadius_pos bB w α A γ J).le) ?_
      intro y hy
      exact P.stationary_fields 1 w s₀ p lγ t hσ q₁ q₂ grid hc cells bB
        (trivial n m l) size (half_pos (curvatureLimit_pos bB w α A γ J)).le
        (mem_closedBall_zero_iff.mp hy) e 1
    have eq : shiftedParent (1 : Edge n m l → GroupQ) (h • Z) = exponential Z h := by
      funext e; simp [shiftedParent,exponential]
    simp only [F,eq,shifted_zero,P.saddle_one w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size,
      Pi.one_apply,sub_zero] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have b := (trivial N M T).perturb (show 0 ≤ |C| * ‖h • Z‖ by positivity)
    (W := P.saddleField w α A γ J B D G σ (exponential Z h)) a
  rw [zero_add,norm_smul,Real.norm_eq_abs] at b
  convert b using 1
  unfold pathCost
  dsimp only [C]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
