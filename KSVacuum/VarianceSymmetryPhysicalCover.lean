import KSVacuum.VarianceSymmetryComparison
import KSVacuum.VarianceSymmetryUniformCover

/-!
# Uniform cover prediction on the actual replicated sequence from root values alone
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

def replicaRate (w : Window k) (α A B β ν : ℝ) :=
  periodRate (gridJetRate w α A B β) (replicationRate (gridJetRate w α A B β) ν)

def replicaCharge (w : Window k) (α A B β ρ U : ℝ) :=
  coverCharge w α A B β ρ (chartRadius w α A (rateOf β) (matrixPrice B β) B/2)
    (gridJetRate w α A B β) (gridExteriorPrice w α A B β)
    (replicaPrice w α A (rateOf β) (matrixPrice B β) B U) (4*|U|) (gridJetPrice w α A B β)

include p bB hρ ratio₀

theorem uniform_replica (A ν U : ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d r : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}, P.GridStep g f g₁ f₁ X Y c B β →
      FitsWindow n m l (extractionDepth w α A B β (replicaRate w α A B β ν) z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G → LowerSymmetry G →
      ∀ (D : Responses g f c),
      0 < ν →
      P.ReplicaValues w α A (rateOf β) (matrixPrice B β) B D G (logBox (replicaRate w α A B β ν) z) ν U →
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
      ∀ D₁ : Responses g₁ f₁ c,
      P.CoverPrediction w α A B β ρ z D D₁ G V
        (limitEntries atTop (P.replicatedJets w α A (rateOf β) (matrixPrice B β) B D G))
        (limUnder atTop (P.replicatedScalar w α A (rateOf β) (matrixPrice B β) B D G z))
        (tensorRate (gridJetRate w α A B β)) (rootJetBudget w α A (rateOf β) (matrixPrice B β) B)
        (replicaCharge w α A B β ρ U) := by
  by_cases h : 0 < gridJetRate w α A B β ∧ 0 < ν
  · have d := replicationRate_pos h.1 h.2
    have e := physicalJetRate_le w α A B β (parentExteriorRate w α A (rateOf β) (matrixPrice B β) B)
    have q := half_pos (chartRadius_pos bB w α A (rateOf β) (matrixPrice B β))
    apply (uniform_cover w p bB hρ ratio₀ q h.1 e d (show 0 ≤ 4*|U| by positivity) A
      (gridExteriorPrice w α A B β) (replicaPrice w α A (rateOf β) (matrixPrice B β) B U) (gridJetPrice w α A B β)).mono
    rintro z hz uz u n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ D hν rep V b D₁
    have f := step.input
    have sz₀ := (sz.mono (le_max_left ..)).mono (le_max_left ..)
    have c₀ := P.physical_bounds w hG p (f.exponent P) t f.grids.child.east.toRepeats
      f.grids.child.north.toRepeats f.cover f.aspect (f.assignment P D) bB sz₀
    have a : logBox (replicaRate w α A B β ν) z ≤ treeDepth (replicaRate w α A B β ν) z :=
      Nat.le_add_right _ _
    have y := P.physical_comparisons w hG p (f.exponent P) t s₁ f.grids.child.east.toRepeats
      f.grids.child.north.toRepeats f.cover f.aspect (f.assignment P D) bB sz₀ a
      ((sz.mono (le_max_right ..)).mono a) rep hν hz uz.le
    exact u P step sz G hG t s₁ D c₀ V b D₁ y
  refine ⟨1/2,by norm_num,by norm_num,?_⟩
  rintro z _ _ n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ D hν
  have f := step.input
  have sz₀ := (sz.mono (le_max_left ..)).mono (le_max_left ..)
  have c₀ := P.physical_bounds w hG p (f.exponent P) t f.grids.child.east.toRepeats
    f.grids.child.north.toRepeats f.cover f.aspect (f.assignment P D) bB sz₀
  exact (h ⟨c₀.rate,hν⟩).elim

end KSVacuum.Haar.Forest.Rect.Mesh
