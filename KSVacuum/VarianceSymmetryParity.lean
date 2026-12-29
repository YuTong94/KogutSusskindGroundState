import KSVacuum.VarianceSymmetryParityMass
import KSVacuum.VarianceSymmetryParityPrediction

/-!
# Uniform physical logarithm estimates for the one-layer-invariant averaged output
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

theorem layer_spacing (hρ : 0 < ρ) :
    Weak.small fun z => threshold ρ (k*z) < w.parent ∧ chord (threshold ρ z) < w.child := by
  apply ((parent_small k ρ (half_pos w.parent_pos)).and (child_small ρ w.child_pos)).mono
  rintro z hz _ ⟨a,b⟩
  refine ⟨a.trans_lt (half_lt_self w.parent_pos),?_⟩
  have h := threshold_pos hρ hz
  have g := sin_le (show 0 ≤ threshold ρ z / 4 by positivity)
  unfold chord
  linarith

include p bB hρ ratio₀

theorem uniform_parity (A : ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d r : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}, P.GridStep g f g₁ f₁ X Y c B β →
      Ordinary P.time → FitsWindow n m l (extractionDepth w α A B β (physicalRate w α A B β) z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G → LowerSymmetry G →
      RepeatingClassical N M 1 G → RepeatingLower N M 1 G →
      ∀ (D : Responses g f c),
      0 < tensorRate (gridJetRate w α A B β) ∧
      RepeatingOutputs n m 1 (P.parityEntries w α A (rateOf β) (matrixPrice B β) B D G) ∧
      BoundedEntries (P.parityEntries w α A (rateOf β) (matrixPrice B β) B D G)
        (tensorRate (gridJetRate w α A B β)) (rootJetBudget w α A (rateOf β) (matrixPrice B β) B) ∧
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
        ∀ D₁ : Responses g₁ f₁ c,
        P.CoverPrediction w α A B β ρ z D D₁ G V
          (P.parityEntries w α A (rateOf β) (matrixPrice B β) B D G) (P.coverScalar w α A (rateOf β) (matrixPrice B β) B D G z)
          (tensorRate (gridJetRate w α A B β)) (rootJetBudget w α A (rateOf β) (matrixPrice B β) B)
          (2 * physicalCharge w α A B β ρ) := by
  apply ((uniform_physical w p bB hρ ratio₀ A).and (layer_spacing w hρ)).mono
  rintro z hz uz ⟨u,v,y⟩ n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step o sz G hG t s₁ r₀ r₁ D
  have h := step.input
  have a := h.grids.child.east.toRepeats
  have b := h.grids.child.north.toRepeats
  have d := h.assignment P D
  have q := h.exponent P
  have sz₀ := (sz.mono (le_max_left ..)).mono (le_max_left ..)
  have t₀ := r₀.tiled (layerTiling N M T)
  have t₁ := r₁.tiled (layerTiling N M T)
  have p₀ := P.cover_paired h.grids.time o w a b h.cover h.aspect r₀ hG p q d t bB r₁ sz₀
  have rate : 0 < tensorRate (gridJetRate w α A B β) :=
    tensorRate_pos (P.physical_bounds w hG p q t a b h.cover h.aspect d bB sz₀).rate
  have j := P.physical_limits w hG p q t s₁ a b h.cover h.aspect d bB sz₀ t₀ t₁ hz uz.le
  refine ⟨rate,p₀.parity,j.2.1.parity,?_⟩
  obtain ⟨r,z₀⟩ := u P step sz G hG t s₁ t₀ t₁ D
  intro V c₀ D₁
  have e := P.restricted_activity_next w V h.grids.time c₀.chordal v y a b h.cover h.aspect
    r₀ r₁ hG p q d t s₁ z
  exact P.parity_prediction w V step.quotient.east.toRepeats step.quotient.north.toRepeats
    step.cover h.aspect rate r (z₀ V c₀ D₁) (z₀ _ (next_round V 1 c₀) D₁) e

end KSVacuum.Haar.Forest.Rect.Mesh
