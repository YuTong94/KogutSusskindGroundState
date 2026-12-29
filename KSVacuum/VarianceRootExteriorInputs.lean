import KSVacuum.VarianceRootExteriorPotential
import KSVacuum.VarianceRootExteriorRaw

/-!
# Exterior control of actual rooted Morse inputs before variance contraction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (e : P.Residual) (j : Fin 6)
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
open Perturbed.Variance.Roots
variable {F : Entries} {o : ℕ}
open Jets
variable (W : Edge n m l → GroupQ) {S : ℕ}
  (eW : Curvature W δ)
  (a : Agree v S V W)

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
  influenceRate saddleChangeCost rowCost eleven variationBound
attribute [local irreducible] rootRate rootPrice rawPrice stationaryExteriorRate
  pullChangeCost pullChangeRate comparisonRadius

def exteriorRadius (w : Window k) (α A γ J B : ℝ) :=
  comparisonRadius (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (freeRadius w α A γ J B) (variationBound w α A γ J) 3

def exteriorInputRate (w : Window k) (α A γ J B : ℝ) :=
  min (pullChangeRate (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (min α γ) (eleven w α A γ J) (freeRadius w α A γ J B)
    (stationaryExteriorRate w α A γ J B) (16*α) 3)
    (rootRate w α A γ J B/4/4/4)

def exteriorInputCost (w : Window k) (α A γ J B : ℝ) :=
  |pullChangeCost (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (min α γ) (eleven w α A γ J) (freeRadius w α A γ J B)
    (saddleChangeCost w α A γ J B) (2*classicalBound w α A γ J 2)
    (16*α) (rawPrice w α A) (rawChangeCost w α A) 3|

theorem exterior_input_nonneg (w : Window k) (α A γ J B : ℝ) :
    0 ≤ exteriorInputCost w α A γ J B := abs_nonneg _

include s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small eW a in
theorem exterior_inputs :
    0 < exteriorRadius w α A γ J B ∧ 0 < exteriorInputRate w α A γ J B ∧
    ∀ j r, ∀ x ∈ closedBall 0 (exteriorRadius w α A γ J B),
      |P.bulkRootInputs w α A γ J B D G V j r x - P.bulkRootInputs w α A γ J B D G W j r x| ≤
        exteriorInputCost w α A γ J B * depthWeight P.scalarGrid
          (exteriorInputRate w α A γ J B) (P.representative v) S (P.bulkRootLabel j) := by
  have z := P.potential_pair v V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small W eW a
  have q : 0 < 16*α := by positivity
  have l : stationaryExteriorRate w α A γ J B ≤ α :=
    z.narrow.trans (by linarith only [q,min_le_left α γ,z.rate])
  have e := (P.physical_split V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small).decay
  refine ⟨z.comparison_positive,lt_min (z.pull_positive q) (by positivity),?_⟩
  have c := small.trans (curvatureLimit_le ..)
  have f : ∀ j r, ∀ u ∈ closedBall 0 (freeRadius w α A γ J B),
      Test u 8 (attenuate P.scalarGrid (16*α) (P.rawLabel j)) (rawPrice w α A)
        (P.rawTerm w G V j r) :=
    fun j r _ hu => P.raw_test (b₀.mono c)
      ((mem_closedBall_zero_iff.mp hu).trans (below_core ..)) p s₀ j r
  have g : ∀ j r, ∀ u ∈ closedBall 0 (freeRadius w α A γ J B),
      |P.rawTerm w G V j r u - P.rawTerm w G W j r u| ≤
        rawChangeCost w α A * depthWeight P.scalarGrid (stationaryExteriorRate w α A γ J B)
          (P.representative v) S (P.rawLabel j) :=
    fun j r _ hu => P.raw_exterior (b₀.mono c) (eW.mono c)
      ((mem_closedBall_zero_iff.mp hu).trans (below_core ..)) p l a s₀ j r
  intro j r x hx
  apply (z.pull_change q P.color_distance (by linarith) f g (rawPrice_nonneg ..) hx j r).trans
  exact mul_le_mul (le_abs_self _) (depth_mono (min_le_left ..) _ _ _) depth_pos.le (abs_nonneg _)

end KSVacuum.Haar.Forest.Rect.Mesh
