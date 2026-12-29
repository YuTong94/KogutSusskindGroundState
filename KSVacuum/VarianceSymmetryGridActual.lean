import KSVacuum.VarianceSymmetryGridCost
import KSVacuum.VarianceRootExterior

/-!
# Uniform fourth-order extraction on a physical rectangular grid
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

attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
attribute [local irreducible] classicalRootCost childChangeCost parentProfilePrice
attribute [local irreducible] parentExteriorRate parentExteriorCost

def gridJetRate (w : Window k) (α A B β : ℝ) :=
  physicalJetRate w α A B β (parentExteriorRate w α A (rateOf β) (matrixPrice B β) B)

def gridExteriorPrice (w : Window k) (α A B β : ℝ) :=
  exteriorPrice (classicalRootCost w α A (rateOf β) (matrixPrice B β) B) (parentExteriorCost w α A (rateOf β) (matrixPrice B β) B)

def gridJetPrice (w : Window k) (α A B β : ℝ) :=
  groupedPrice (parentPrice w α A (rateOf β) (matrixPrice B β) B) (parentProfilePrice w α A (rateOf β) (matrixPrice B β) B)

include p bB hρ ratio₀

/-- The rate and the coefficient budget depend only on uniform estimates.
No smoothness, derivative or exterior comparison hypotheses remain. -/
theorem uniform_grid (A : ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d r : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}, P.GridStep g f g₁ f₁ X Y c B β →
      FitsWindow n m l (extractionDepth w α A B β (gridJetRate w α A B β) z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G → LowerSymmetry G →
      ∀ (D : Responses g f c),
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
      ∀ D₁ : Responses g₁ f₁ c,
      P.GridExtraction w α A B β ρ z (chartRadius w α A (rateOf β) (matrixPrice B β) B/2)
        (gridJetRate w α A B β) (gridExteriorPrice w α A B β)
        (gridJetPrice w α A B β) D D₁ G V := by
  apply (uniform_grid_exterior w p bB hρ ratio₀ A (parentExteriorRate w α A (rateOf β) (matrixPrice B β) B)
    (parentExteriorCost w α A (rateOf β) (matrixPrice B β) B)).mono
  rintro z _ _ u n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ D
  have f := step.input
  have sz₀ := (sz.mono (le_max_left ..)).mono (le_max_left ..)
  have a := P.parentExteriorRate_pos w hG p (f.exponent P) t f.grids.child.east.toRepeats
    f.grids.child.north.toRepeats f.cover f.aspect (f.assignment P D) bB sz₀
  refine u P step sz G hG t s₁ D a ?_
  intro i hi
  exact P.parentCoefficient_exterior w hG p (f.exponent P) t f.grids.child.east.toRepeats
    f.grids.child.north.toRepeats f.cover f.aspect (f.assignment P D) bB sz₀ hi

end KSVacuum.Haar.Forest.Rect.Mesh
