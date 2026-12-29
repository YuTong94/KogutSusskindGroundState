import KSVacuum.RootedJetDiagonal

/-!
# An explicit source obtained by zeroing every entry from the requested rank onward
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

def lowerEntries (j r : ℕ) (G : Entries) : Entries :=
  fun a b => if Local.rank a b < Local.rank j r then G a b else 0

theorem lower_earlier (j r : ℕ) (G : Entries) : Earlier j r G (lowerEntries j r G) := by
  intro a b _ _ e
  rw [lowerEntries,ite_eq_left e]

theorem lower_zero (j r : ℕ) (G : Entries) : lowerEntries j r G j r = 0 := by
  simp [lowerEntries]

theorem controlled_zero (r : ℕ) (α : ℝ) (h : 0 ≤ A) : Controlled (0 : Coefficient r) α A := by
  intro v
  simp [h]

theorem bound_nonneg (s : Series.Admissible G α A) : 0 ≤ A := by
  refine le_trans (tsum_nonneg ?_) (s 0 3 (by unfold Local.Listed; omega) (by decide) 0).2
  exact fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _)

theorem lower_admissible (j r : ℕ) (s : Series.Admissible G α A) :
    Series.Admissible (lowerEntries j r G) α A := by
  intro a b u e
  rw [lowerEntries]
  split
  · exact s a b u e
  exact controlled_zero b α (bound_nonneg s)

theorem lower_symmetric (j r : ℕ) (t : ClassicalSymmetry G) :
    ClassicalSymmetry (lowerEntries j r G) := by
  intro b e
  rw [lowerEntries]
  split
  · exact t b e
  intro v i y g
  simp [colourSum]

theorem principal_zero (r : ℕ) (α A γ J B : ℝ) (D : Responses g f c) :
    P.principal w α A γ J B D x (0 : Coefficient r) = 0 := by
  have e : P.vertex w α A γ J B D 0 0 x (0 : Coefficient r) = 0 := by
    funext Y
    simp [vertex,jointRoot,rootAction,evaluate,Series.contribution]
  rw [principal,e,iteratedFDeriv_zero]
  rfl

theorem diagonal_zero (j r : ℕ) (α A γ J B : ℝ) (D : Responses g f c) :
    P.diagonalTensor w α A γ J B D L₀ j (0 : Coefficient r) = 0 := by
  funext v q
  simp [diagonalTensor,principalCell,P.principal_zero]

include s₀ p lγ cells bB size t q₁ q₂ grid hc

theorem source_lower (hr : r ∈ rowDegrees j₀) :
    P.sourceTensor w α A γ J B D G L₀ j₀ r =
      P.rescaledJets w α A γ J B D (lowerEntries j₀ r G) L₀ j₀ r := by
  rw [P.sourceTensor_earlier w s₀ p lγ t q₁ q₂ grid hc cells bB size
    (lower_admissible j₀ r s₀) (lower_symmetric j₀ r t) (lower_earlier j₀ r G) L₀ hr,
    sourceTensor,lower_zero,P.diagonal_zero,sub_zero]

/-- The recurrence is an identity of functions on all cover labels, for any cutoff. -/
theorem finite_recursion (hr : r ∈ rowDegrees j₀) :
    P.rescaledJets w α A γ J B D G L₀ j₀ r =
      P.diagonalTensor w α A γ J B D L₀ j₀ (G j₀ r) +
      P.rescaledJets w α A γ J B D (lowerEntries j₀ r G) L₀ j₀ r := by
  rw [← P.source_lower w s₀ p lγ t q₁ q₂ grid hc cells bB size L₀ hr,sourceTensor,
    add_sub_cancel]

end KSVacuum.Haar.Forest.Rect.Mesh
