import KSVacuum.VarianceSymmetryGrid
import KSVacuum.VarianceSymmetrySlots
import KSVacuum.VarianceSymmetryCompact

/-!
# Keeping the strong physical derivative rate while enlarging the Taylor box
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


def WindowExtraction {n m l N M T : ℕ} (P : Mesh k N M T n m l)
    [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
    (w : Window k) (α A B β ρ z R μ ν E : ℝ) (K : ℕ → ℕ → ℝ)
    {d r : ℕ} {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}
    (D : Responses g f c) (D₁ : Responses g₁ f₁ c) (G : Entries)
    (V : Edge n m l → GroupQ) : Prop :=
  let γ := rateOf β
  let J := matrixPrice B β
  let L := treeDepth ν z
  Assignment D₁ γ J (8192*B) ∧
    BoundedEntries (P.rescaledJets w α A γ J B D G L) (tensorRate μ)
      (tensorPrice k R (curvatureLimit w α A γ J B / 2) μ E K) ∧
    P.FiniteParent w α A γ J B ρ z D G V L D₁
      (parentCharge k (stepConstant w α A B β ρ) E |quadraticCost J| K)

variable {ν : ℝ} (hν : 0 < ν) (reduce : ν ≤ μ)
include p bB hρ ratio₀ hR m₀ hν reduce

/-- Reducing the rate used to set the window size must not recursively
reduce the rate used to bound the output tensor tails. -/
theorem uniform_window (A E : ℝ) (K : ℕ → ℕ → ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d r : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}, P.GridStep g f g₁ f₁ X Y c B β →
      FitsWindow n m l (extractionDepth w α A B β ν z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G → LowerSymmetry G →
      ∀ (D : Responses g f c),
      P.ParentBounds w α A (rateOf β) (matrixPrice B β) B D G R
        (curvatureLimit w α A (rateOf β) (matrixPrice B β) B / 2) μ E K →
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
      ∀ D₁ : Responses g₁ f₁ c,
      P.WindowExtraction w α A B β ρ z R μ ν E K D D₁ G V := by
  apply (uniform_grid_extraction w p bB hρ ratio₀ hR hν (reduce.trans m₀) A E K).mono
  rintro z _ _ u n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ D e V h D₁
  have f := step.input
  have s := (sz.mono (le_max_left ..)).mono (le_max_left ..)
  have b := sz.mono (le_max_right ..)
  obtain ⟨a,_,result⟩ := u P step sz G hG t s₁ D (P.parentBounds_reduce w e hν reduce) V h D₁
  have y := P.rescaledJets_slots w hG p (f.exponent P) t f.grids.child.east.toRepeats
    f.grids.child.north.toRepeats f.cover f.aspect (f.assignment P D) bB s (treeDepth ν z)
  exact ⟨a,⟨P.rescaledJets_admissible w (treeDepth ν z) e b,result.1,result.2.1,y⟩,result⟩

end KSVacuum.Haar.Forest.Rect.Mesh
