import KSVacuum.VarianceSymmetryHistoryIntegral

/-!
# Exact derivative of the restricted microscopic path law with respect to the descending reference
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

namespace GridRun
variable {t : GridRun X Y c B β n} {i : ℕ} {R : ℝ}
  {scale scalar price : ℕ → ℝ} {G : ℕ → Entries}
  (s : t.HistorySteps α A ρ scale G scalar price)
  {φ : (t.level 0).Links → ℝ≥0∞} (m : Measurable φ)

open Set

/-- The correction contains the complete cube masses and the microscopic weight. -/
def pathRatio (t : GridRun X Y c B β n) (α A ρ : ℝ) (scale : ℕ → ℝ)
    (G : ℕ → Entries) (φ : (t.level 0).Links → ℝ≥0∞) (i : ℕ) (hi : i ≤ n) (p : t.Path) :=
  historyExp (t.adjustment α A ρ scale G i hi p) * φ (p 0)

include s m
theorem HistorySteps.ratio_measurable (hi : i ≤ n) :
    Measurable (t.pathRatio α A ρ scale G φ i hi) :=
  (s.adjustment_measurable hi).exp.ennreal_ofReal.mul (m.comp (measurable_pi_apply 0))

theorem HistorySteps.ratio_map (hi : i ≤ n) :
    ((s.referencePath i hi).restrict (t.pathTests scale ρ i)).withDensity
      (t.pathRatio α A ρ scale G φ i hi) =
    Measure.map (t.record i hi)
      (((t.level 0).haar.restrict (t.passes scale ρ i hi)).withDensity φ) := by
  ext D d
  let f : t.Path → ℝ≥0∞ := D.indicator fun p => φ (p 0)
  have u : Measurable f := (m.comp (measurable_pi_apply 0)).indicator d
  rw [withDensity_apply _ d,Measure.map_apply (t.record_measurable hi) d,
    withDensity_apply _ (t.record_measurable hi d),← lintegral_indicator d,
    ← lintegral_indicator (t.record_measurable hi d)]
  refine Eq.trans ?_ ((s.reference_integral hi u).trans ?_)
  · apply lintegral_congr
    intro p
    by_cases a : p ∈ D <;> simp [a,pathRatio,f]
  apply lintegral_congr
  intro x
  have e : t.record i hi x 0 = x := t.record_apply hi x (Nat.zero_le i)
  by_cases a : t.record i hi x ∈ D <;> simp [a,f,e]

/-- Both laws may be further restricted to any Borel history event, including
strict tests. The microscopic normalization is solely the scalar multiplier. -/
theorem HistorySteps.ratio_restrict (hi : i ≤ n) {D : Set t.Path}
    (d : MeasurableSet D) (Z : ℝ≥0∞) :
    (((s.referencePath i hi).restrict (t.pathTests scale ρ i)).restrict D).withDensity
      (Z⁻¹ • t.pathRatio α A ρ scale G φ i hi) =
    (Measure.map (t.record i hi)
      (Z⁻¹ • ((t.level 0).haar.restrict (t.passes scale ρ i hi)).withDensity φ)).restrict D := by
  rw [← restrict_withDensity d,withDensity_smul _ (s.ratio_measurable m hi),s.ratio_map m hi,
    Measure.map_smul _ (t.record_measurable hi).aemeasurable]

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
