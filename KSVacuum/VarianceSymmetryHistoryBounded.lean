import KSVacuum.VarianceSymmetryHistoryTelescope
import KSVacuum.RootedJetGridCharges

/-!
# The reference identity with the same scalar and uniform error as the restricted density
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

variable {i : ℕ} (t : GridRun X Y c B β n) {W : Finset (Σ k : ℕ, Window k)}
  {z : ℕ → ℝ} (p : 0 < z 0) (a : i ≤ n) (uses : t.Uses W) {R D : ℝ}
  (s : t.HistorySteps α A ρ z (t.lists α A G) (t.scalars α A G z) (t.charges α A ρ))
  {φ : (t.level 0).Links → ℝ≥0∞} (m : Measurable φ)
  (d₀ : 0 ≤ D)
  (in₀ : ∀ x ∈ (t.level 0).good ρ (z 0), φ x ≠ ⊤ ∧ 0 < (φ x).toReal ∧
    |log (φ x).toReal - (R - (t.level 0).energy G (z 0) x)| ≤ D * (t.level 0).sites * z 0 ^ 4)

include p a uses s m d₀ in₀

/-- The logarithmic error is the same for every further cut of the paths.
Choosing `Z` as the total microscopic mass normalizes the original law. -/
theorem GridRun.bounded_ratio :
    ∃ ε : t.Path → ℝ, Measurable ε ∧
      (∀ q ∈ t.pathTests z ρ i, |ε q| ≤
        4 * (D + windowCharge W α A B β ρ) * (t.level i).sites * z i ^ 4) ∧
      ∀ (Z : ℝ≥0∞) (L : Set t.Path), MeasurableSet L →
        ((s.referencePath i a).restrict (L ∩ t.pathTests z ρ i)).withDensity
          (fun q => Z⁻¹ * historyExp
            ((R + ∑ j ∈ range i, t.scalars α A G z j) -
              (t.level i).energy (t.lists α A G i) (z i) (q i) + ε q)) =
        (Measure.map (t.record i a)
          (Z⁻¹ • ((t.level 0).haar.restrict (t.passes z ρ i a)).withDensity φ)).restrict L := by
  refine ⟨_,s.ratioError_measurable m (R := R) a,fun q h => ?_,fun Z L l => ?_⟩
  · have e := t.accumulated (W := W) (α := α) (A := A) (ρ := ρ)
      s.spacing p a uses d₀ le_rfl
    exact (s.ratioError_bound (R := R) in₀ a h).trans e
  rw [← Measure.restrict_restrict l]
  refine Eq.trans (withDensity_congr_ae ?_) (s.ratio_restrict m a l Z)
  apply ae_restrict_of_ae
  filter_upwards [ae_restrict_mem (t.pathTests_measurable z ρ i)] with q h
  exact congrArg (Z⁻¹ * ·) (s.ratio_exact (R := R) in₀ a h).1.symm

end KSVacuum.Haar.Forest.Rect.Mesh
