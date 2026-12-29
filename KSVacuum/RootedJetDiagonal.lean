import KSVacuum.RootedJetCells

/-!
# The exact diagonal of every extracted finite box tensor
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
variable (Z : Edge n m l → Color) (h : ℝ)
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
  (hs : σ ∈ Set.Ioo (0:ℝ) 1)
open Perturbed.Variance.Roots
variable {τ H₀ : ℝ} {F : Coefficient r} (hF : Controlled F τ H₀) (hp : 0 < τ)
variable {G' : Entries} {s' : ℝ} {o j₀ : ℕ}
  (s₁ : Series.Admissible G' α A) (t₁ : ClassicalSymmetry G') (hs' : |s'| ≤ 1)
open Linearized
variable {q : ℕ}
variable (a : Earlier j₀ r G G')
open MinimumPath
attribute [local irreducible] graphPrice pathPrice jointPrice higherPrice childPrice parentPrice
open Uneven.Slab.Elliptic.Exhaustion hiding origin
variable (L₀ : ℕ)

include s₀ p lγ cells bB size t q₁ q₂ grid hc s₁ t₁ a in
/-- Change at a fixed parent before normalization and choice of tree directions. -/
theorem parent_row_change (hr : r ∈ rowDegrees j₀) :
    iteratedFDeriv ℝ r (P.orderChart w α A γ J B D G j₀ (root v)) 0 -
      iteratedFDeriv ℝ r (P.orderChart w α A γ J B D G' j₀ (root v)) 0 =
    P.principalCell w α A γ J B D v (G j₀ r) - P.principalCell w α A γ J B D v (G' j₀ r) := by
  apply Eq.trans _ (P.parentSource_diagonal v w s₀ p lγ t q₁ q₂ grid hc cells bB
    size s₁ t₁ a hr)
  cases j₀ with
  | zero => rw [P.source_zero,P.source_zero]
  | succ o =>
    have ho : o ≤ 3 := by have h := (row_mem.mp hr).1.orders; omega
    rw [P.orderChart_profile,P.orderChart_profile,P.source_succ,P.source_succ]
    have e := P.profile_difference v 1 w s₀ p lγ t q₁ q₂ grid hc cells bB (trivial n m l) size
      (half_pos (curvatureLimit_pos bB w α A γ J)).le s₁ a.rows ho r
    rw [P.direct_congr v w a.rows] at e
    exact e

/-- The same-degree contribution including the scale and Taylor normalizations. -/
def diagonalTensor (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (L j : ℕ) (F : Coefficient r) : Coefficient r := fun v q =>
  ((k:ℝ) / (k:ℝ)^j) * (P.principalCell w α A γ J B D (project n m l v) F
    (fun i => insertColour (treePick n m l L v (q i).1) (axis (q i).2)) / (r.factorial : ℝ))

/-- Removing the diagonal isolates the term with strictly earlier input entries. -/
def sourceTensor (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (L : ℕ) : Entries :=
  fun j r => P.rescaledJets w α A γ J B D G L j r - P.diagonalTensor w α A γ J B D L j (G j r)

theorem orderChart_root (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (j : ℕ) (v : Energy.Lattice) :
    P.orderChart w α A γ J B D G j (root (project n m l v)) =
      P.orderChart w α A γ J B D G j v := by
  funext Y
  rw [orderChart,orderChart,root_projects]

include s₀ p lγ cells bB size t q₁ q₂ grid hc s₁ t₁ a

theorem tensor_change (hr : r ∈ rowDegrees j₀) :
    P.rescaledJets w α A γ J B D G L₀ j₀ r - P.rescaledJets w α A γ J B D G' L₀ j₀ r =
    P.diagonalTensor w α A γ J B D L₀ j₀ (G j₀ r) -
      P.diagonalTensor w α A γ J B D L₀ j₀ (G' j₀ r) := by
  funext v q
  have e := P.parent_row_change (project n m l v) w s₀ p lγ t q₁ q₂ grid hc cells bB
    size s₁ t₁ a hr
  rw [P.orderChart_root,P.orderChart_root] at e
  simp only [Pi.sub_apply,rescaledJets,parentJets,jetTensor,diagonalTensor,← mul_sub,
    ← sub_div,← _root_.sub_apply,e]

theorem sourceTensor_earlier (hr : r ∈ rowDegrees j₀) :
    P.sourceTensor w α A γ J B D G L₀ j₀ r = P.sourceTensor w α A γ J B D G' L₀ j₀ r := by
  have e := P.tensor_change w s₀ p lγ t q₁ q₂ grid hc cells bB size s₁ t₁ a L₀ hr
  rw [sourceTensor,sourceTensor,← sub_eq_zero,sub_sub_sub_comm,e,sub_self]

end KSVacuum.Haar.Forest.Rect.Mesh
