import KSVacuum.VarianceSymmetryHistoryStep

/-!
# Exact regular histories as ordered tests on a finite list of rectangular meshes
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

/-- Every listed level is evaluated from the original microscopic links. -/
def historyField : ∀ i, i ≤ n → (t.level 0).Links → (t.level i).Links
  | 0, _ => id
  | i+1, hi => (t.move i hi).P.block ∘ historyField i (Nat.le_of_succ_le hi)

theorem historyField_measurable (hi : i ≤ n) : Measurable (t.historyField i hi) := by
  induction i with
  | zero => exact measurable_id
  | succ i a => exact (t.move i hi).P.block_measurable.comp (a (Nat.le_of_succ_le hi))

/-- All tests through the indicated level, including that level. -/
def passes (i : ℕ) (hi : i ≤ n) :=
  {x | ∀ j, ∀ hj : j ≤ i, t.historyField j (hj.trans hi) x ∈
    (t.level j).good ρ (scale j)}

theorem passes_zero : t.passes scale ρ 0 (Nat.zero_le n) = (t.level 0).good ρ (scale 0) := by
  ext x
  refine ⟨fun a => a 0 le_rfl, fun a j hj => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hj
  exact a

theorem passes_next (hi : i < n) :
    t.passes scale ρ (i+1) hi = t.passes scale ρ i hi.le ∩
      t.historyField (i+1) hi ⁻¹' (t.level (i+1)).good ρ (scale (i+1)) := by
  ext x
  constructor
  · exact fun h => ⟨fun j hj => h j (Nat.le_succ_of_le hj), h _ le_rfl⟩
  intro h j hj
  obtain e|e := hj.eq_or_lt
  · subst j
    exact h.2
  exact h.1 j (Nat.le_of_lt_succ e)

theorem passes_measurable (hi : i ≤ n) : MeasurableSet (t.passes scale ρ i hi) := by
  induction i with
  | zero =>
    rw [passes_zero]
    exact (GridLevel.good_closed ..).measurableSet
  | succ i a =>
    rw [passes_next]
    exact (a (Nat.le_of_succ_le hi)).inter
      (t.historyField_measurable hi (GridLevel.good_closed ..).measurableSet)

structure HistorySteps (α A ρ : ℝ) (scale : ℕ → ℝ) (G : ℕ → Entries)
    (scalar price : ℕ → ℝ) : Prop where
  spacing : ∀ i, ∀ hi : i < n, scale (i+1) = (t.move i hi).k * scale i
  step : ∀ i, ∀ hi : i < n, (t.move i hi).HistoryStep α A ρ (scale i)
    (G i) (G (i+1)) (scalar i) (price i)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
