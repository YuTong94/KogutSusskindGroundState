import KSVacuum.VarianceSymmetryHistoryDemand
import KSVacuum.VarianceSymmetryHistoryCancel

/-!
# Cancellation of one step while retaining the past fields and every regularity test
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

theorem HistorySteps.demand_next (hi : i < n) {y : (t.level (i+1)).Links}
    (a : y ∈ (t.level (i+1)).good ρ ((t.move i hi).k * scale i)) (m : Measurable f) :
    s.demand (i+1) hi f y =
      ∫⁻ x in (t.level i).good ρ (scale i),
        historyExp ((t.level i).energy (G i) (scale i) x +
          log ((t.move i hi).fullMass α A (scale i) (G i) y)) *
        s.demand i hi.le (t.guarded scale ρ i hi f) x ∂(s.step i hi).reference y := by
  have g : y ∈ (t.level (i+1)).good ρ (scale (i+1)) := by rwa [s.spacing i hi]
  rw [HistorySteps.demand,s.descend_next hi y (s.test_measurable hi m),
    ← lintegral_indicator (GridLevel.good_closed ..).measurableSet]
  apply lintegral_congr_ae
  filter_upwards [(s.step i hi).reference_block a] with x hx
  have e : ∀ p : t.Path, p i = x →
      t.correctedTest α A ρ scale G (i+1) hi f (t.write (i+1) (y,p)) =
        historyExp ((t.level i).energy (G i) (scale i) x +
          log ((t.move i hi).fullMass α A (scale i) (G i) y)) *
        t.correctedTest α A ρ scale G i hi.le (t.guarded scale ρ i hi f) p := by
    intro p hp
    rw [corrected_write hi g a (show (t.move i hi).P.block (p i) = y by rwa [hp]),hp]
  refine Eq.trans (lintegral_congr_ae ((s.descend_fixed hi.le x).mono e)) ?_
  rw [lintegral_const_mul' _ _ (historyExp_ne _)]
  by_cases b : x ∈ (t.level i).good ρ (scale i)
  · rw [indicator_of_mem b]
    rfl
  rw [indicator_of_notMem b]
  exact (congrArg (_ * ·) (s.demand_outside hi.le (f := t.guarded scale ρ i hi f) b)).trans
    (mul_zero _)

theorem HistorySteps.demand_reduce (hi : i < n) (m : Measurable f) :
    (∫⁻ y, s.demand (i+1) hi f y ∂(t.level (i+1)).haar) =
      ∫⁻ x, s.demand i hi.le (t.guarded scale ρ i hi f) x ∂(t.level i).haar := by
  let V := (t.level (i+1)).good ρ (scale (i+1))
  let U := (t.level i).good ρ (scale i)
  have v : MeasurableSet V := (GridLevel.good_closed ..).measurableSet
  have u : MeasurableSet U := (GridLevel.good_closed ..).measurableSet
  have w : MeasurableSet (U ∩ (t.move i hi).P.block ⁻¹' V) :=
    u.inter ((t.move i hi).P.block_measurable v)
  have d : V.indicator (s.demand (i+1) hi f) = s.demand (i+1) hi f := by
    funext y
    by_cases a : y ∈ V
    · exact indicator_of_mem a _
    exact (indicator_of_notMem a _).trans (s.demand_outside hi a).symm
  have c := (s.step i hi).reference_cancel (s.demand_measurable hi.le
    (guarded_measurable (scale := scale) (ρ := ρ) hi m))
  rw [← d,lintegral_indicator v]
  refine Eq.trans ?_ (c.trans ?_)
  · unfold V
    rw [s.spacing i hi]
    exact setLIntegral_congr_fun (GridLevel.good_closed ..).measurableSet
      fun _ a => s.demand_next hi a m
  rw [← s.spacing i hi,← lintegral_indicator w]
  apply lintegral_congr
  intro x
  by_cases a : x ∈ U ∩ (t.move i hi).P.block ⁻¹' V
  · exact indicator_of_mem a _
  rw [indicator_of_notMem a]
  by_cases q : x ∈ U
  · exact (s.guarded_outside hi (fun j => a ⟨q,j⟩)).symm
  exact (s.demand_outside hi.le q).symm

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
