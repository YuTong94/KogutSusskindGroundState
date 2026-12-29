import KSVacuum.VarianceSymmetryHistoryPush

/-!
# Normalization after the regularity cut and comparison with the full partition function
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
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

variable {L H R θ D γ J K : ℝ}

namespace GridLevel
variable (U : GridLevel X Y c B β)

def partition (φ : U.Links → ℝ≥0∞) := ∫⁻ x, φ x ∂U.haar

def law (φ : U.Links → ℝ≥0∞) := (U.partition φ)⁻¹ • U.haar.withDensity φ

variable {U} {φ f : U.Links → ℝ≥0∞} {D : Set U.Links} {K : ℝ≥0∞}

theorem law_probability (p : 0 < U.partition φ) (q : U.partition φ ≠ ⊤) :
    IsProbabilityMeasure (U.law φ) := by
  constructor
  rw [law,_root_.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel p.ne' q

theorem law_test (m : Measurable φ) (u : Measurable f) (d : MeasurableSet D) :
    (∫⁻ x in D, f x ∂U.law φ) = (U.partition φ)⁻¹ *
      ∫⁻ x in D, f x * φ x ∂U.haar := by
  rw [← lintegral_indicator d,law,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ m (u.indicator d),← lintegral_indicator d]
  congr 1
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply,mul_comm,Set.indicator_mul_left]

theorem law_bound (m : Measurable φ) (u : Measurable f) (d : MeasurableSet D)
    (h : (∫⁻ x in D, f x * φ x ∂U.haar) ≤ K * ∫⁻ x in D, φ x ∂U.haar) :
    (∫⁻ x in D, f x ∂U.law φ) ≤ K := by
  rw [law_test m u d]
  refine le_trans (mul_le_mul_right (h.trans (mul_le_mul_right
    (setLIntegral_le_lintegral D φ) _)) _) ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right bot_le (ENNReal.inv_mul_le_one _)

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
