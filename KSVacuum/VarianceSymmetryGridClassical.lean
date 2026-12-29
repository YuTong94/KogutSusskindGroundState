import KSVacuum.VarianceSymmetryGridProfiles
import KSVacuum.RectHomotopyExterior

/-!
# The physical grid estimate with all classical hypotheses discharged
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

attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
attribute [local irreducible] classicalRootCost childChangeCost
include p bB hρ ratio₀

theorem uniform_grid_classical (A ν C₁ : ℝ) (K : ℕ → ℝ) :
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
      (∀ i ≤ 3, ∀ x : Vert n m l, ∀ Z, ‖Z‖ ≤ chartRadius w α A (rateOf β) (matrixPrice B β) B/2 →
        Costed K Z (P.parentProfile w α A (rateOf β) (matrixPrice B β) B D G 1 i x)) →
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
      ∀ D₁ : Responses g₁ f₁ c,
      P.GridExtraction w α A B β ρ z (chartRadius w α A (rateOf β) (matrixPrice B β) B/2)
        (physicalJetRate w α A B β ν) (exteriorPrice (classicalRootCost w α A (rateOf β) (matrixPrice B β) B) C₁)
        (groupedPrice (parentPrice w α A (rateOf β) (matrixPrice B β) B) K) D D₁ G V := by
  apply (uniform_grid_profiles w p bB hρ ratio₀ A ν
    (classicalRootCost w α A (rateOf β) (matrixPrice B β) B) C₁ K).mono
  rintro z _ _ u n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ D hν
  have f := step.input
  have sz₀ := (sz.mono (le_max_left ..)).mono (le_max_left ..)
  have x := P.classical_root_exterior w hG p (f.exponent P) t f.grids.child.east.toRepeats
    f.grids.child.north.toRepeats f.cover f.aspect (f.assignment P D) bB sz₀
  exact u P step sz G hG t s₁ D hν x

end KSVacuum.Haar.Forest.Rect.Mesh
