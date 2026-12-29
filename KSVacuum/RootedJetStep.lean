import KSVacuum.RootedJetFormula
import KSVacuum.VarianceSymmetrySlots

/-!
# The finite recursion in terms of the linear minimizing lift and earlier entries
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
variable (pA : 0 ≤ A) (b₁ : Series.Slot) (Z₁ : Fin r → Edge n m l → Color)

include s₀ p lγ cells bB size t q₁ q₂ grid hc

/-- The diagonal substitutes untruncated child slots on all legs. The only cutoff
in this finite output is the final choice of parent directions. -/
theorem box_recursion (symm : SlotSymmetry G) (hr : r ∈ rowDegrees j₀) :
    P.rescaledJets w α A γ J B D G L₀ j₀ r =
      P.boxAction w α A γ J B D L₀ j₀ (G j₀ r) +
      P.rescaledJets w α A γ J B D (lowerEntries j₀ r G) L₀ j₀ r := by
  have e := row_mem.mp hr
  rw [P.finite_recursion w s₀ p lγ t q₁ q₂ grid hc cells bB size L₀ hr,
    P.diagonal_formula w p lγ q₁ q₂ grid hc cells bB size (s₀ j₀ r e.1 e.2) p L₀
      (bound_nonneg s₀) (symm j₀ r e.1 e.2)]

theorem box_symmetric (symm : SlotSymmetry G) (hr : r ∈ rowDegrees j₀)
    (v : Energy.Lattice) (q : Slots r) (σ : Equiv.Perm (Fin r)) :
    P.boxAction w α A γ J B D L₀ j₀ (G j₀ r) v (q ∘ σ) =
      P.boxAction w α A γ J B D L₀ j₀ (G j₀ r) v q := by
  have e := row_mem.mp hr
  rw [← P.diagonal_formula w p lγ q₁ q₂ grid hc cells bB size (s₀ j₀ r e.1 e.2) p L₀
    (bound_nonneg s₀) (symm j₀ r e.1 e.2)]
  have u := P.tensor_change w s₀ p lγ t q₁ q₂ grid hc cells bB size
    (lower_admissible j₀ r s₀) (lower_symmetric j₀ r t) (lower_earlier j₀ r G) L₀ hr
  rw [lower_zero,P.diagonal_zero,sub_zero] at u
  simp only [← u,Pi.sub_apply,
    P.rescaledJets_permutation w s₀ p lγ t q₁ q₂ grid hc cells bB size L₀ j₀ r v
      e.1.orders.1 q σ,
    P.rescaledJets_permutation w (lower_admissible j₀ r s₀) p lγ (lower_symmetric j₀ r t)
      q₁ q₂ grid hc cells bB size L₀ j₀ r v e.1.orders.1 q σ]

end KSVacuum.Haar.Forest.Rect.Mesh
