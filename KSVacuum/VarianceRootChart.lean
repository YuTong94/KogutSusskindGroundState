import KSVacuum.VarianceRootBulk
import KSVacuum.VarianceRootRaw
import KSVacuum.RectBulkDerivatives

/-!
# Splitting the physical transformed inputs with disjoint chart and interaction roots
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
open Perturbed.Variance.Roots

def rootRate (w : Window k) (α A γ J B : ℝ) :=
  pullRate (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
    (min α γ) (eleven w α A γ J) (freeRadius w α A γ J B) (16*α) 3

def rootPrice (w : Window k) (α A γ J B : ℝ) :=
  pullCost (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
    (min α γ) (eleven w α A γ J) (freeRadius w α A γ J B) (16*α) (rawPrice w α A) 3

attribute [local irreducible] pullCost pullRate rawPrice freeRadius rowCost eleven
  curvatureLimit zLimit cubeRadius chargeWidth

structure BulkRoots (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) : Prop where
  split : P.BulkSplit w α A γ J B D G V
  compact : CompactRange (Perturbed.Radial.pin (I := P.Residual) (sampleClip w α A γ J B))
  decay : 0 < rootRate w α A γ J B
  price : 0 ≤ rootPrice w α A γ J B
  localized : ∀ y t j, Test y 8 (attenuate P.scalarGrid (rootRate w α A γ J B) (P.bulkRootLabel t))
    (rootPrice w α A γ J B) (P.bulkRootInputs w α A γ J B D G V t j)

def halfTrace {I : Type} [Fintype I] [DecidableEq I] (Q : Mat (I × Fin 3)) :=
  (1/2 : ℝ) * (cfc log Q).trace

include s₀ p lγ cells bB b₀ small q₁ q₂ t grid hc size

theorem physical_split : P.BulkRoots w α A γ J B D G V := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have a := free_pos bB w α A γ J
  have e := cube_limit w α A γ J B
  have y := lt_min p lγ
  have l : ∀ z ∈ closedBall 0 (freeRadius w α A γ J B),
      Spatial P.scalarGrid (min α γ) 11 (eleven w α A γ J) z (P.classical w D G 1 V) :=
    fun _ => P.leading_orders V w s₀ p lγ cells b₀ small
  have b := b₀.mono (small.trans (curvatureLimit_le ..))
  have d : 0 < 16*α := by positivity
  have c := rawPrice_nonneg w α A
  have o : ∀ t i, ∀ z ∈ closedBall 0 (freeRadius w α A γ J B),
      Test z 8 (attenuate P.scalarGrid (16*α) (P.rawLabel t)) (rawPrice w α A)
        (P.rawTerm w G V t i) :=
    fun t i z hz => P.raw_test b ((mem_closedBall_zero_iff.mp hz).trans (below_core ..)) p s₀ t i
  have f := pull_range q a e y l d c
  refine ⟨?_,q.compact_pin a,f.1,f.2,pull_test q a e y l P.color_distance d c o⟩
  exact pull_split q a e y l P.color_distance d c o
    (fun i _ hz => P.raw_total b ((mem_closedBall_zero_iff.mp hz).trans (below_core ..)) G i)

theorem physical_log_center :
    forwardLog (freeRadius w α A γ J B) (P.classical w D G 1 V) 0 =
      halfTrace (I := P.Residual) (averaged (freeRadius w α A γ J B) (P.classical w D G 1 V) 0) := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have a := free_pos bB w α A γ J
  have y := lt_min p lγ
  have l : ∀ z ∈ closedBall 0 (freeRadius w α A γ J B),
      Spatial P.scalarGrid (min α γ) 11 (eleven w α A γ J) z (P.classical w D G 1 V) :=
    fun _ => P.leading_orders V w s₀ p lγ cells b₀ small
  exact log_at_center q a y l

end KSVacuum.Haar.Forest.Rect.Mesh
