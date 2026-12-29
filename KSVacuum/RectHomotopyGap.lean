import KSVacuum.RectHomotopyWindow
import KSVacuum.RectHomotopyHessian

/-!
# Quadratic matching for the actual Taylor list on successive rectangular grids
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
open Uneven Uneven.Slab Uneven.Slab.Elliptic
variable [NeZero X] [NeZero Y]
  {g₁ f₁ : AxisMap r} (step : P.GridStep g f g₁ f₁ X Y c B β)
  (D₁ : Responses g₁ f₁ c) (R₁ : Edge N M T → ℍ)
  (room : FitsWindow n m l (depthAt w α A (rateOf β) (matrixPrice B β) B))

include step s₀ p t room

theorem GridStep.window_gap (D : Responses g f c) (L : ℕ) (fit : FitsWindow n m l L) :
    |P.quadraticGap w α A (rateOf β) (matrixPrice B β) B D G L D₁ (root v) V| ≤
      quadraticCost (matrixPrice B β) * exp (-rateOf β * L) := by
  rw [step.gap_identity P v V w s₀ p t D₁ room D L]
  exact window_quadratic V (step.assignment P D₁) (step.input.exponent P) fit v

theorem GridStep.quadratic_gap (D : Responses g f c) (L : ℕ) (fit : FitsWindow n m l L)
    {μ : ℝ} (m : μ ≤ rateOf β) :
    |P.quadraticGap w α A (rateOf β) (matrixPrice B β) B D G L D₁ (root v) V| ≤
      |quadraticCost (matrixPrice B β)| * exp (-μ * L) := by
  refine (step.window_gap P v V w s₀ p t D₁ room D L fit).trans ?_
  exact mul_le_mul (le_abs_self _) (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg m) (Nat.cast_nonneg _))) (exp_pos _).le (abs_nonneg _)

end KSVacuum.Haar.Forest.Rect.Mesh
