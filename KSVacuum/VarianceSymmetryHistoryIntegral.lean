import KSVacuum.VarianceSymmetryHistoryReduce

/-!
# The descending probability on paths recovers all tested unnormalized Haar integrals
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
open Set ProbabilityTheory
variable {t : GridRun X Y c B β n} {i : ℕ} {R : ℝ}
  {scale scalar price : ℕ → ℝ} {G : ℕ → Entries}
  (s : t.HistorySteps α A ρ scale G scalar price)

variable {f : t.Path → ℝ≥0∞}

theorem HistorySteps.demand_integral (hi : i ≤ n) (m : Measurable f) :
    (∫⁻ y, s.demand i hi f y ∂(t.level i).haar) =
      ∫⁻ x in t.passes scale ρ i hi, f (t.record i hi x) ∂(t.level 0).haar := by
  induction i generalizing f with
  | zero =>
    rw [← lintegral_indicator (t.passes_measurable _ _ hi),← t.record_tests]
    apply lintegral_congr
    intro x
    rw [HistorySteps.demand,s.descend_zero,correctedTest]
    by_cases e : t.record 0 hi x ∈ t.pathTests scale ρ 0 <;>
      simp [e,adjustment,GridMove.historyExp_zero]
  | succ i ih =>
    have e := t.historyField_measurable hi
      ((t.level (i+1)).good_closed ρ (scale (i+1))).measurableSet
    rw [s.demand_reduce hi m,ih (f := t.guarded scale ρ i hi f) (Nat.le_of_succ_le hi)
      (guarded_measurable hi m),
      passes_next,Set.inter_comm,← setLIntegral_indicator e]
    apply setLIntegral_congr_fun (t.passes_measurable _ _ (Nat.le_of_succ_le hi))
    intro x a
    have b : t.record (i+1) hi x ∈ t.pathTests scale ρ (i+1) ↔
        t.historyField (i+1) hi x ∈ (t.level (i+1)).good ρ (scale (i+1)) := by
      change x ∈ t.record (i+1) hi ⁻¹' t.pathTests scale ρ (i+1) ↔ _
      rw [t.record_tests,passes_next,Set.mem_inter_iff]
      exact and_iff_right a
    change (t.pathTests scale ρ (i+1)).indicator f (t.record (i+1) hi x) = _
    simp only [Set.indicator,b,Set.mem_preimage]

theorem HistorySteps.reference_integral (hi : i ≤ n) (m : Measurable f) :
    (∫⁻ p in t.pathTests scale ρ i, historyExp (t.adjustment α A ρ scale G i hi p) * f p
      ∂s.referencePath i hi) =
      ∫⁻ x in t.passes scale ρ i hi, f (t.record i hi x) ∂(t.level 0).haar := by
  rw [← lintegral_indicator (t.pathTests_measurable _ _ _)]
  exact (s.referencePath_test hi (s.test_measurable hi m)).trans (s.demand_integral hi m)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
