import KSVacuum.RectHomotopyGraph
import KSVacuum.VarianceCostFinite
import KSVacuum.VarianceRootCalculus

/-!
# Uniform derivative bounds for a tensor evaluated on the stationary field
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
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
  (hs : σ ∈ Set.Ioo (0:ℝ) 1)
open Perturbed.Variance.Roots
variable {τ H₀ : ℝ} {F : Coefficient r} (hF : Controlled F τ H₀) (hp : 0 < τ)

def graphPrice (w : Window k) (α A γ J B : ℝ) (i : ℕ) :=
  graphRate w α A γ J B i ^ i

def jointPrice (w : Window k) (τ H : ℝ) (r i : ℕ) :=
  unitCost i r τ (rate k i (jetConstant w i)) * H

def pathPrice (w : Window k) (α A γ J B τ H : ℝ) (r : ℕ) :=
  mixedComp (jointPrice w τ H r) (graphPrice w α A γ J B)

def traceRoot (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (x : Vert N M T) (F : Coefficient r)
    (X : Edge n m l → Color) (σ : ℝ) :=
  evaluate F (root x) (P.saddleField w α A γ J B D G σ (shiftedParent V X))

include s₀ p lγ cells bB size t q₁ q₂ grid hc b₀ sδ hX

include hσ in
theorem graph_cost :
    Costed (graphPrice w α A γ J B) X₀
      (Coordinates.graph (freeRadius w α A γ J B) (fun X => P.classical w D G σ (shiftedParent V X))) := by
  have z := P.stationary_graph V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ hX
  exact ⟨contDiffAt_infty.mpr (fun n => (z n).smooth),fun n => by
    simpa only [one_mul,graphPrice] using (z n).bound n le_rfl⟩

include hF hp

include hσ in
theorem outer_cost :
    Costed (jointPrice w τ H₀ r) (X₀,P.saddle w α A γ J B D G σ (shiftedParent V X₀))
      (P.jointRoot w F V x) := by
  have q := b₀.mono (parent_half w sδ)
  have j := P.raised_core V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ hX
  have a := hX.trans (chartRadius_lt ..).le
  exact ⟨contDiffAt_infty.mpr fun n => P.joint_smooth w x (jetBound w n) q j a hF hp
    (tensor_nonneg hF),fun n => P.joint_bound w x (jetBound w n) q j a hF hp (tensor_nonneg hF)⟩

include hσ in
theorem trace_cost :
    Costed (pathPrice w α A γ J B τ H₀ r) X₀
      (fun X => P.traceRoot w α A γ J B D G V x F X σ) :=
  (P.graph_cost V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ hX).comp
    (P.outer_cost x V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ hX hF hp)

include hs in
theorem trace_smooth (n' : ℕ) :
    ContDiffAt ℝ n' (Function.uncurry (P.traceRoot w α A γ J B D G V x F)) (X₀,σ) := by
  have y := P.joint_saddle V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ hX hs
  have u : |σ| ≤ 1 := (abs_of_pos hs.1).trans_le hs.2.le
  have z := P.outer_cost x V w s₀ p lγ t u q₁ q₂ grid hc cells bB b₀ size sδ hX hF hp
  exact (contDiffAt_infty.mp z.smooth n').comp
    (f := fun a : Parameters n m l => (a.1,Coordinates.point (freeRadius w α A γ J B) (P.interpolated w D G V a)))
    (X₀,σ) (contDiffAt_fst.prodMk (y.1 n'))

end KSVacuum.Haar.Forest.Rect.Mesh
