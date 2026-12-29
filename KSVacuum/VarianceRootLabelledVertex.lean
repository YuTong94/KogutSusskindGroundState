import KSVacuum.VarianceRootLabelledSaddle
import KSVacuum.RootedJetAverage

/-!
# Every classical root after substitution at the physical identity graph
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
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
variable {τ : ℝ} (slow : α ≤ flatExponent w γ J B) (pτ : 0 < τ) (margin₀ : τ < 6*α)

def flatVertexPrice (w : Window k) (α A γ J B μ C : ℝ) (d r : ℕ) :=
  chainPrice 8 (multiplicity k+9) (5*α-2*α) (flatRootPrice w d μ C r)
    (max (flatSaddlePrice w α A γ J B (5*α) r) 1) 3 r

def flatPathPrice (w : Window k) (α A γ J B : ℝ) (r : ℕ) :=
  ∑ d ∈ Icc 3 10, flatVertexPrice w α A γ J B α A d r

def flatCellPrice (w : Window k) (α A γ J B : ℝ) (r : ℕ) :=
  flatVertexPrice w α A γ J B γ (3*exp γ*J) 2 r + flatPathPrice w α A γ J B r

theorem flatVertex_nonneg (w : Window k) (α A γ J B μ C : ℝ) (d r : ℕ) :
    0 ≤ flatVertexPrice w α A γ J B μ C d r :=
  (flatRoot_nonneg ..).trans (chain_floor ..)

theorem flatCell_nonneg (w : Window k) (α A γ J B : ℝ) (r : ℕ) :
    0 ≤ flatCellPrice w α A γ J B r :=
  add_nonneg (flatVertex_nonneg ..) (sum_nonneg fun _ _ => flatVertex_nonneg ..)

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ slow

theorem vertex_labelled {μ C : ℝ} {a : Coefficient r} (j : Controlled a μ C)
    (hp : α ≤ μ) (o : ℕ) :
    Labelled (Grid.torus n m l) parentSite (2*α) o
      (flatVertexPrice w α A γ J B μ C r o) 0 (P.parentCell x) ∅
        (P.vertex w α A γ J B D G σ x a ∘ bundleParent n m l) := by
  have z := P.scalarSaddle_zero w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size
  have f := P.scalarSaddle_labelled w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size slow
    (by positivity : 0 < 5*α) (by linarith) o
  have j' : Labelled (Grid.torus n m l) P.mixSite (5*α) o (flatRootPrice w r μ C o)
      (graphField (P.scalarSaddle w α A γ J B D G σ) 0) (P.parentCell x) ∅ (P.mixedRoot w a x) := by
    rw [graphField_zero z]
    exact (P.mixedRoot_labelled x w j (p.trans_le hp) o).reduce (by linarith)
  exact j'.compose (by positivity : 0 < 2*α) (by linarith) P.mixed_packed
    (zero_le_one.trans (le_max_right ..)) f.graph

theorem pathFunction_labelled (o : ℕ) :
    Labelled (Grid.torus n m l) parentSite (2*α) o
      (flatPathPrice w α A γ J B o) 0 (P.parentCell x) ∅
        ((fun Z => P.pathFunction w α A γ J B D G 1 x Z σ) ∘ bundleParent n m l) := by
  apply Labelled.sum (E := fun d => flatVertexPrice w α A γ J B α A d o)
    (F := fun d => P.vertex w α A γ J B D G σ x (G 0 d) ∘ bundleParent n m l) (Icc 3 10)
  intro d hd
  obtain ⟨a,c⟩ := mem_Icc.mp hd
  exact P.vertex_labelled x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size slow
    (s₀ 0 d (by unfold Local.Listed; omega) (by simp; omega)) le_rfl o

end KSVacuum.Haar.Forest.Rect.Mesh
