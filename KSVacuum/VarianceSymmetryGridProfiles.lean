import KSVacuum.VarianceSymmetryProfiles
import KSVacuum.VarianceSymmetryGrid

/-!
# Closing the quadratic term and the classical derivative estimates on a pair of actual grids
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

open Perturbed.Variance.Roots

/-- Use the smaller of the classical influence rate and the rate supplied
by the four positive-order coefficients. -/
def physicalJetRate (w : Window k) (α A B β ν : ℝ) :=
  min (min α (min (rateOf β) (influenceRate w α A (rateOf β) (matrixPrice B β) B))) ν

theorem physicalJetRate_le (α A B β ν : ℝ) :
    physicalJetRate w α A B β ν ≤ rateOf β :=
  (min_le_left ..).trans ((min_le_right ..).trans (min_le_left ..))


attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
include p bB hρ ratio₀

theorem uniform_grid_profiles (A ν C₀ C₁ : ℝ) (K : ℕ → ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d r : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}, P.GridStep g f g₁ f₁ X Y c B β →
      FitsWindow n m l (extractionDepth w α A B β (physicalJetRate w α A B β ν) z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G → LowerSymmetry G →
      ∀ (D : Responses g f c),
      0 < ν →
      ExteriorAt (P.parentValue w α A (rateOf β) (matrixPrice B β) B D G)
        (curvatureLimit w α A (rateOf β) (matrixPrice B β) B/2)
        (min α (min (rateOf β) (influenceRate w α A (rateOf β) (matrixPrice B β) B))) C₀ →
      (∀ i ≤ 3, ExteriorAt (fun W => P.parentCoefficient w α A (rateOf β) (matrixPrice B β) B D G W i)
        (curvatureLimit w α A (rateOf β) (matrixPrice B β) B) ν C₁) →
      (∀ i ≤ 3, ∀ x : Vert n m l, ∀ Z, ‖Z‖ ≤ chartRadius w α A (rateOf β) (matrixPrice B β) B/2 →
        Costed K Z (P.parentProfile w α A (rateOf β) (matrixPrice B β) B D G 1 i x)) →
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
      ∀ D₁ : Responses g₁ f₁ c,
      P.GridExtraction w α A B β ρ z (chartRadius w α A (rateOf β) (matrixPrice B β) B/2)
        (physicalJetRate w α A B β ν) (exteriorPrice C₀ C₁)
        (groupedPrice (parentPrice w α A (rateOf β) (matrixPrice B β) B) K) D D₁ G V := by
  by_cases q : 0 < physicalJetRate w α A B β ν
  · have a := half_pos (chartRadius_pos bB w α A (rateOf β) (matrixPrice B β))
    have b := physicalJetRate_le w α A B β ν
    apply (uniform_grid_extraction w p bB hρ ratio₀ a q b A (exteriorPrice C₀ C₁)
      (groupedPrice (parentPrice w α A (rateOf β) (matrixPrice B β) B) K)).mono
    rintro z _ _ u n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ D hν base higher price
    have f := step.input
    have sz₀ := (sz.mono (le_max_left ..)).mono (le_max_left ..)
    have e := P.parentBounds_of_profiles w hG p (f.exponent P) t f.grids.child.east.toRepeats
      f.grids.child.north.toRepeats f.cover f.aspect (f.assignment P D) bB sz₀
      (lt_min_iff.mp q).1 hν base higher price
    exact u P step sz G hG t s₁ D e
  refine ⟨1/2,by norm_num,by norm_num,?_⟩
  rintro z _ _ n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ D hν
  have g := step.input.exponent P
  exact (q (lt_min (lt_min p (lt_min g
    (P.rate_positive w hG p g (step.input.assignment P D) bB))) hν)).elim

end KSVacuum.Haar.Forest.Rect.Mesh
