import KSVacuum.RectBulkSpatial

/-!
# Reducing local bulk estimates to the averaged Hessian chart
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

def sampleClip (w : Window k) (α A γ J B : ℝ) :=
  clipRadius (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (freeRadius w α A γ J B) 3

def localizedPrice (w : Window k) (α A γ J B ε C₀ D₀ : ℝ) :=
  inputCost (multiplicity k*8) ε (rawCost w α A) C₀ D₀ (sampleClip w α A γ J B) 3

def LocalChart (w : Window k) (α A γ J B ε C₀ D₀ : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) :=
  ChartBounds P.scalarGrid ε C₀ D₀ (freeRadius w α A γ J B) (sampleClip w α A γ J B)
    (P.classical w D G 1 V)

theorem color_distance (i j : P.Scalar) (e : i.1 = j.1) : P.scalarGrid.d i j = 0 := by
  change (Grid.torus n m l).d (P.location i) (P.location j) = 0
  rw [show P.location i = P.location j from congrArg P.address e,Grid.zero]

include s₀ p lγ cells bB b₀ small q₁ q₂ t grid hc size

theorem chart_local (e : ε ≤ 4*α) (ct : P.LocalChart w α A γ J B ε C₀ D₀ D G V) :
    LocalData P.scalarGrid (inputRate ε) (localizedPrice w α A γ J B ε C₀ D₀)
      (P.bulkInputs w α A γ J B D G V) := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have hf := (P.polynomial_regularity V w s₀ p lγ cells b₀ small).1
  have b := b₀.mono (small.trans (curvatureLimit_le ..))
  apply q.local_inputs (free_pos bB w α A γ J) (cube_limit ..) hf
    (U := P.lowerTerms G V w) (B₀ := rawCost w α A) ct _ P.color_distance
  intro i hi x hx
  rw [mem_closedBall_zero_iff] at hx
  exact P.lower_local V w s₀ p b x e i hi (hx.trans (below_core ..))

end KSVacuum.Haar.Forest.Rect.Mesh
