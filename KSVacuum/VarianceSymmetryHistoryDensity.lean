import KSVacuum.VarianceSymmetryHistoryRun
import KSVacuum.VarianceSymmetryHistoryPropagation

/-!
# Exact unnormalized densities through every retained scale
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
variable (t : GridRun X Y c B β n) {i : ℕ} (scale : ℕ → ℝ) (ρ : ℝ)

open Set

def historyDensity (φ : (t.level 0).Links → ℝ≥0∞) :
    ∀ i, i ≤ n → (t.level i).Links → ℝ≥0∞
  | 0, _ => ((t.level 0).good ρ (scale 0)).indicator φ
  | i+1, hi => (t.move i hi).promote ρ (scale i) (historyDensity φ i (Nat.le_of_succ_le hi))

theorem historyDensity_next (φ : (t.level 0).Links → ℝ≥0∞) (hi : i < n) :
    t.historyDensity scale ρ φ (i+1) hi =
      (t.move i hi).promote ρ (scale i) (t.historyDensity scale ρ φ i hi.le) := rfl

variable {ρ} {t : GridRun X Y c B β n} {i : ℕ} {R : ℝ}
  {scale scalar price : ℕ → ℝ} {G : ℕ → Entries}
  (s : t.HistorySteps α A ρ scale G scalar price)
  {φ : (t.level 0).Links → ℝ≥0∞} (m : Measurable φ)

include s m

theorem HistorySteps.borel (hi : i ≤ n) :
    Measurable (t.historyDensity scale ρ φ i hi) ∧
      ∀ x, x ∉ (t.level i).good ρ (scale i) → t.historyDensity scale ρ φ i hi x = 0 := by
  induction i with
  | zero =>
    rw [historyDensity]
    exact ⟨m.indicator (GridLevel.good_closed ..).measurableSet,fun _ h => indicator_of_notMem h _⟩
  | succ i a =>
    rw [historyDensity_next,s.spacing i hi]
    exact ⟨(s.step i hi).promote_measurable (a (Nat.le_of_succ_le hi)).1,
      fun _ h => GridMove.promote_outside h⟩

theorem HistorySteps.tracked
    (a : ∀ x ∈ (t.level 0).good ρ (scale 0), φ x ≠ ⊤ ∧ 0 < (φ x).toReal ∧
    |log (φ x).toReal - (R - (t.level 0).energy (G 0) (scale 0) x)| ≤ E)
    (hi : i ≤ n) :
    (t.level i).Tracked ρ (scale i) (G i) (R + ∑ j ∈ Finset.range i, scalar j)
      (E + ∑ j ∈ Finset.range i, GridMove.expense (t.level j) (scale j) (price j))
      (t.historyDensity scale ρ φ i hi) := by
  induction i with
  | zero =>
    obtain ⟨v,w⟩ := s.borel m hi
    rw [sum_range_zero,sum_range_zero,add_zero,add_zero]
    refine ⟨v,w,fun x q => ?_⟩
    obtain ⟨f,p,b⟩ := a x q
    rw [historyDensity,indicator_of_mem q]
    exact history_interval f p b
  | succ i ih =>
    rw [sum_range_succ,sum_range_succ,← add_assoc R,← add_assoc E,historyDensity_next,
      s.spacing i hi]
    exact (s.step i hi).tracked (ih (Nat.le_of_succ_le hi))

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
