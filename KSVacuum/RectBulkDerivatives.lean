import KSVacuum.RectBulkReduction
import KSVacuum.MorseSpatial

/-!
# The eleven classical derivative estimates for a rectangular step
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
open Perturbed.Variance
open Jets
variable {ε C C₀ D₀ : ℝ}

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

def eleven (w : Window k) (α A γ J : ℝ) :=
  boundedOrders (fun r => classicalCost k r α (jetConstant w r) A γ J) 11

include s₀ p lγ cells b₀ small in
theorem leading_orders {x : P.Scalar → ℝ} (hx : x ∈ closedBall 0 (freeRadius w α A γ J B)) :
    Spatial P.scalarGrid (min α γ) 11 (eleven w α A γ J) x (P.classical w D G 1 V) := by
  have v : ∀ r, [NeZero r] → P.Decays w r (min α γ) (classicalCost k r α (jetConstant w r) A γ J)
      (P.classical w D G 1) :=
    fun r _ => P.classical_decay s₀ p cells lγ (jetBound w r) (by simp)
  have a := lt_min p lγ
  have h := b₀.mono (small.trans (curvatureLimit_le ..))
  exact P.decays_spatial V w x v a (by linarith) h
    ((mem_closedBall_zero_iff.mp hx).trans (below_core ..)) 11

def stepExponent (w : Window k) (α A γ J B : ℝ) :=
  transformRate (multiplicity k * 8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (min α γ) (eleven w α A γ J) (freeRadius w α A γ J B) 3

def stepInverse (w : Window k) (α A γ J B : ℝ) :=
  transformPrice (multiplicity k * 8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (min α γ) (eleven w α A γ J) (freeRadius w α A γ J B) 3

def stepJacobian (w : Window k) (α A γ J B : ℝ) :=
  determinantPrice (multiplicity k * 8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (min α γ) (eleven w α A γ J) (freeRadius w α A γ J B) 3

attribute [local irreducible] transformPrice transformRate determinantPrice eleven

theorem step_exponent (α A γ J B : ℝ) : stepExponent w α A γ J B ≤ α :=
  (transform_le ..).trans (min_le_left ..)

include s₀ p lγ cells bB b₀ small q₁ q₂ t grid hc size

theorem chart_derivatives :
    P.LocalChart w α A γ J B (stepExponent w α A γ J B) (stepInverse w α A γ J B)
      (stepJacobian w α A γ J B) D G V := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  exact q.chart_bounds (free_pos bB w α A γ J) (cube_limit ..) (lt_min p lγ)
    (fun _ => P.leading_orders V w s₀ p lγ cells b₀ small)

end KSVacuum.Haar.Forest.Rect.Mesh
