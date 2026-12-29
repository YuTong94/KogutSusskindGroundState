import KSVacuum.VarianceSymmetryGridClassical
import KSVacuum.VarianceRootProfileCost

/-!
# Uniform physical derivative bounds at every order in the finite grid step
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
  (hR : 0 < R) (hμ : 0 < μ) (hQ : 0 ≤ Q)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian


attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
attribute [local irreducible] classicalRootCost childChangeCost parentProfilePrice
include p bB hρ ratio₀

/-- This form needs only the exterior estimate for the positive-order roots.
All derivative, angle, curvature, assignment and quadratic estimates are applied
to the actual fields and the actual pair of grids. -/
theorem uniform_grid_exterior (A ν C₁ : ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d r : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}, P.GridStep g f g₁ f₁ X Y c B β →
      FitsWindow n m l (extractionDepth w α A B β (physicalJetRate w α A B β ν) z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G → LowerSymmetry G →
      ∀ (D : Responses g f c),
      0 < ν →
      (∀ i ≤ 3, ExteriorAt (fun W => P.parentCoefficient w α A (rateOf β) (matrixPrice B β) B D G W i)
        (curvatureLimit w α A (rateOf β) (matrixPrice B β) B) ν C₁) →
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
      ∀ D₁ : Responses g₁ f₁ c,
      P.GridExtraction w α A B β ρ z (chartRadius w α A (rateOf β) (matrixPrice B β) B/2)
        (physicalJetRate w α A B β ν) (exteriorPrice (classicalRootCost w α A (rateOf β) (matrixPrice B β) B) C₁)
        (groupedPrice (parentPrice w α A (rateOf β) (matrixPrice B β) B)
          (parentProfilePrice w α A (rateOf β) (matrixPrice B β) B)) D D₁ G V := by
  apply (uniform_grid_classical w p bB hρ ratio₀ A ν C₁
    (parentProfilePrice w α A (rateOf β) (matrixPrice B β) B)).mono
  rintro z _ _ u n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ D hν higher
  have f := step.input
  have sz₀ := (sz.mono (le_max_left ..)).mono (le_max_left ..)
  refine u P step sz G hG t s₁ D hν higher ?_
  intro i hi x Z hZ
  exact P.parentProfile_cost x 1 w hG p (f.exponent P) t f.grids.child.east.toRepeats
    f.grids.child.north.toRepeats f.cover f.aspect (f.assignment P D) bB (trivial n m l) sz₀
    (half_pos (curvatureLimit_pos bB w α A (rateOf β) (matrixPrice B β))).le hZ hi

end KSVacuum.Haar.Forest.Rect.Mesh
