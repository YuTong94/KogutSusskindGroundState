import KSVacuum.VarianceSymmetryUniform
import KSVacuum.RectHomotopyGap

/-!
# Deriving the finite-volume estimates for consecutive actual response grids
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k : ℕ} (w : Window k) {α A B β μ ρ R Q : ℝ}
  (p : 0 < α) (bB : 0 < B) (hρ : 0 < ρ) (ratio₀ : RatioOK k (ratePrice B β))
  (hR : 0 < R) (hμ : 0 < μ) (m₀ : μ ≤ rateOf β)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian


/-- The assigned quadratic term belongs to the new grid. The remaining
entries are the scaled Taylor coefficients of the rooted functions. -/
def GridExtraction {n m l N M T : ℕ} (P : Mesh k N M T n m l)
    [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
    (w : Window k) (α A B β ρ z R μ E : ℝ) (K : ℕ → ℕ → ℝ)
    {d r : ℕ} {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}
    (D : Responses g f c) (D₁ : Responses g₁ f₁ c) (G : Entries)
    (V : Edge n m l → GroupQ) : Prop :=
  let γ := rateOf β
  let J := matrixPrice B β
  let L := treeDepth μ z
  Assignment D₁ γ J (8192*B) ∧
    Series.Admissible (P.rescaledJets w α A γ J B D G L) (tensorRate μ)
      (tensorPrice k R (curvatureLimit w α A γ J B / 2) μ E K) ∧
    P.FiniteParent w α A γ J B ρ z D G V L D₁
      (parentCharge k (stepConstant w α A B β ρ) E |quadraticCost J| K)

include p bB hρ ratio₀ hR hμ m₀

theorem uniform_grid_extraction (A E : ℝ) (K : ℕ → ℕ → ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d r : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}, P.GridStep g f g₁ f₁ X Y c B β →
      FitsWindow n m l (extractionDepth w α A B β μ z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G → LowerSymmetry G →
      ∀ (D : Responses g f c),
      P.ParentBounds w α A (rateOf β) (matrixPrice B β) B D G R
        (curvatureLimit w α A (rateOf β) (matrixPrice B β) B / 2) μ E K →
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
      ∀ D₁ : Responses g₁ f₁ c, P.GridExtraction w α A B β ρ z R μ E K D D₁ G V := by
  apply (uniform_parent_extraction w p bB hρ ratio₀ hR hμ
    (abs_nonneg (quadraticCost (matrixPrice B β))) A E K).mono
  rintro z _ _ u n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ D e V h D₁
  have a := (sz.mono (le_max_left ..)).mono (le_max_left ..)
  have b := sz.mono (le_max_right ..)
  refine ⟨step.assignment P D₁,u P step.input sz G hG t s₁ D e V h D₁ ?_⟩
  intro x
  exact (step.quadratic_gap P x V w hG p t D₁ a D (treeDepth μ z) b m₀).trans
    (gap_tail hμ le_rfl (abs_nonneg _))

end KSVacuum.Haar.Forest.Rect.Mesh
