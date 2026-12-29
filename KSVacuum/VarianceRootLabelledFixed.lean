import KSVacuum.VarianceRootLabelledOrders

/-!
# A single fixed exponent for all finite rescaled tensors and their triangular sources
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
variable {L₀ : ℕ} (fit : FitsWindow n m l L₀)

def flatTensorPrice (w : Window k) (α A γ J B : ℝ) (o r : ℕ) :=
  |(k:ℝ)/(k:ℝ)^o| * flatTreePrice α (flatOrderPrice w α A γ J B o r) r

include p lγ cells bB size q₁ q₂ grid hc slow fit

include s₀ t in
/-- The loss of rate in intermediate contractions is paid from spatial
compression before the flat-field tree tensors are extracted. -/
theorem rescaledJets_fixed (ho : o ≤ 4) (hr : r ∈ rowDegrees o) :
    Controlled (P.rescaledJets w α A γ J B D G L₀ o r) α
      (flatTensorPrice w α A γ J B o r) := by
  have e := (row_mem.mp hr).1
  have a : 0 < r := by unfold Local.Listed at e; omega
  apply controlled_scale (G := P.parentJets w α A γ J B D G L₀ o r)
  apply flat_tree_controlled (P.orderChart w α A γ J B D G o) fit p a
  exact fun v => P.orderChart_labelled w s₀ p lγ t q₁ q₂ grid hc cells bB size slow v ho r

/-- The bound on the source only uses admissibility of the strictly
earlier entries. In particular it needs no bound on the unknown output. -/
theorem lowerJets_fixed (ho : o ≤ 4) (hr : r ∈ rowDegrees o)
    (a : Series.Admissible (lowerEntries o r G) α A)
    (b : ClassicalSymmetry (lowerEntries o r G)) :
    Controlled (P.rescaledJets w α A γ J B D (lowerEntries o r G) L₀ o r) α
      (flatTensorPrice w α A γ J B o r) :=
  P.rescaledJets_fixed w a p lγ b q₁ q₂ grid hc cells bB size slow fit ho hr

include s₀ t in
theorem source_fixed (ho : o ≤ 4) (hr : r ∈ rowDegrees o) :
    Controlled (P.sourceTensor w α A γ J B D G L₀ o r) α
      (flatTensorPrice w α A γ J B o r) := by
  rw [P.source_lower w s₀ p lγ t q₁ q₂ grid hc cells bB size L₀ hr]
  exact P.lowerJets_fixed w p lγ q₁ q₂ grid hc cells bB size slow fit ho hr
    (lower_admissible o r s₀) (lower_symmetric o r t)

end KSVacuum.Haar.Forest.Rect.Mesh
