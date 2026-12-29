import KSVacuum.VarianceSymmetryHistoryDensity

/-!
# The chart density realizes the pushforward of the restricted microscopic weight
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
include s m

theorem HistorySteps.history_test (hi : i ≤ n) {ψ : (t.level i).Links → ℝ≥0∞}
    (a : Measurable ψ) (p : ∀ y, ψ y ≠ ⊤) :
    (∫⁻ x in t.passes scale ρ i hi, ψ (t.historyField i hi x) * φ x ∂(t.level 0).haar) =
      ∫⁻ y, ψ y * t.historyDensity scale ρ φ i hi y ∂(t.level i).haar := by
  induction i with
  | zero =>
    rw [passes_zero,historyDensity]
    simp_rw [← Set.indicator_mul_right _ ψ φ]
    rw [lintegral_indicator (GridLevel.good_closed ..).measurableSet]
    rfl
  | succ i ih =>
    let h := t.move i hi
    let D := (t.level (i+1)).good ρ (h.k * scale i)
    let χ : (t.level i).Links → ℝ≥0∞ := fun y => D.indicator ψ (h.P.block y)
    have q : MeasurableSet D := (GridLevel.good_closed ..).measurableSet
    have v : Measurable χ := (a.indicator q).comp h.P.block_measurable
    have f (x) : χ x ≠ ⊤ := by
      by_cases d : h.P.block x ∈ D <;> simp [χ,d,p]
    have w := s.borel m (Nat.le_of_succ_le hi)
    have e : ((t.level i).good ρ (scale i)).indicator (t.historyDensity scale ρ φ i (Nat.le_of_succ_le hi)) =
        t.historyDensity scale ρ φ i (Nat.le_of_succ_le hi) := by
      funext x
      by_cases d : x ∈ (t.level i).good ρ (scale i)
      · exact indicator_of_mem d _
      exact (indicator_of_notMem d _).trans (w.2 x d).symm
    have u := (s.step i hi).promote_test w.1 a p
    rw [e] at u
    rw [historyDensity_next]
    refine Eq.trans ?_ ((ih (Nat.le_of_succ_le hi) v f).trans u)
    rw [passes_next,Set.inter_comm,s.spacing i hi,← setLIntegral_indicator
      (t.historyField_measurable hi q)]
    apply setLIntegral_congr_fun (t.passes_measurable _ _ (Nat.le_of_succ_le hi))
    intro x _
    by_cases d : t.historyField (i+1) hi x ∈ D
    · exact (indicator_of_mem (mem_preimage.mpr d) _).trans
        (congrArg (· * φ x) (indicator_of_mem d ψ).symm)
    exact (indicator_of_notMem (fun j => d (mem_preimage.mp j)) _).trans
      ((congrArg (· * φ x) (indicator_of_notMem d ψ)).trans (zero_mul _)).symm

theorem HistorySteps.history_map (hi : i ≤ n) :
    Measure.map (t.historyField i hi)
      (((t.level 0).haar.restrict (t.passes scale ρ i hi)).withDensity φ) =
      (t.level i).haar.withDensity (t.historyDensity scale ρ φ i hi) := by
  ext D d
  let ψ : (t.level i).Links → ℝ≥0∞ := D.indicator (fun _ => 1)
  have p (y) : ψ y ≠ ⊤ := by
    by_cases u : y ∈ D <;> simp [ψ,u]
  have z := s.history_test m hi (ψ := ψ) (measurable_const.indicator d) p
  rw [Measure.map_apply (t.historyField_measurable hi) d,withDensity_apply _
    (t.historyField_measurable hi d),withDensity_apply _ d,← lintegral_indicator
    (t.historyField_measurable hi d),← lintegral_indicator d]
  refine Eq.trans ?_ (z.trans ?_)
  · apply lintegral_congr
    intro x
    by_cases u : t.historyField i hi x ∈ D <;> simp [ψ,u]
  apply lintegral_congr
  intro x
  by_cases u : x ∈ D <;> simp [ψ,u]

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
