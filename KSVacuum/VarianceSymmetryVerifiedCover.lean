import KSVacuum.VarianceSymmetryOutputs

/-!
# A physical cover prediction with no auxiliary comparison or smoothness assumptions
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

open MeshTiling
attribute [local irreducible] orderRate orderPrice

def physicalRate (w : Window k) (α A B β : ℝ) :=
  replicaRate w α A B β (orderRate w α A (rateOf β) (matrixPrice B β) B)

def physicalCharge (w : Window k) (α A B β ρ : ℝ) :=
  replicaCharge w α A B β ρ (orderPrice w α A (rateOf β) (matrixPrice B β) B)

include p bB hρ ratio₀

theorem uniform_physical (A : ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d r : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}, P.GridStep g f g₁ f₁ X Y c B β →
      FitsWindow n m l (extractionDepth w α A B β (physicalRate w α A B β) z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G → LowerSymmetry G →
      RepeatingClassical N M T G → RepeatingLower N M T G →
      ∀ (D : Responses g f c),
      RepeatingOutputs n m l (P.coverEntries w α A (rateOf β) (matrixPrice B β) B D G) ∧
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
        ∀ D₁ : Responses g₁ f₁ c,
        P.CoverPrediction w α A B β ρ z D D₁ G V
          (P.coverEntries w α A (rateOf β) (matrixPrice B β) B D G) (P.coverScalar w α A (rateOf β) (matrixPrice B β) B D G z)
          (tensorRate (gridJetRate w α A B β)) (rootJetBudget w α A (rateOf β) (matrixPrice B β) B)
          (physicalCharge w α A B β ρ) := by
  apply (uniform_replica w p bB hρ ratio₀ A (orderRate w α A (rateOf β) (matrixPrice B β) B)
    (orderPrice w α A (rateOf β) (matrixPrice B β) B)).mono
  rintro z _ _ u n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ r₀ r₁ D
  have f := step.input
  have a := f.grids.child.east.toRepeats
  have b := f.grids.child.north.toRepeats
  have d := f.assignment P D
  have q := f.exponent P
  have sz₀ := (sz.mono (le_max_left ..)).mono (le_max_left ..)
  have y := order_range (P := P) w 1 a b f.cover f.aspect hG p q d t bB (trivial n m l) sz₀
    (curvatureLimit_pos bB w α A (rateOf β) (matrixPrice B β)).le
  have fit : FitsWindow n m l (logBox (physicalRate w α A B β) z) :=
    (sz.mono (le_max_right ..)).mono (Nat.le_add_right _ 10)
  have l := replica_values (P := P) w a b f.cover f.aspect r₀ r₁ hG p q d t bB sz₀ fit
  exact ⟨P.cover_periodic w hG p q t a b f.cover f.aspect d bB sz₀ r₀ r₁,
    u P step sz G hG t s₁ D y.1 l⟩

end KSVacuum.Haar.Forest.Rect.Mesh
