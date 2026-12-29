import KSVacuum.VarianceSymmetryHistoryAdjustment
import KSVacuum.VarianceSymmetryHistoryDescend

/-!
# Test functions for a corrected descending history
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

def correctedTest (t : GridRun X Y c B β n) (α A ρ : ℝ) (scale : ℕ → ℝ)
    (G : ℕ → Entries) (i : ℕ) (hi : i ≤ n) (f : t.Path → ℝ≥0∞) :=
  (t.pathTests scale ρ i).indicator
    (fun p => historyExp (t.adjustment α A ρ scale G i hi p) * f p)

def guarded (t : GridRun X Y c B β n) (scale : ℕ → ℝ) (ρ : ℝ)
    (i : ℕ) (hi : i < n) (f : t.Path → ℝ≥0∞) :=
  ((t.pathTests scale ρ (i+1)).indicator f) ∘ t.extendPath i hi

theorem guarded_measurable (hi : i < n) (m : Measurable f) :
    Measurable (t.guarded scale ρ i hi f) :=
  (m.indicator (t.pathTests_measurable _ _ _)).comp (t.extendPath_measurable hi)

def HistorySteps.demand (i : ℕ) (hi : i ≤ n) (f : t.Path → ℝ≥0∞)
    (y : (t.level i).Links) :=
  ∫⁻ p, t.correctedTest α A ρ scale G i hi f p ∂s.descend i hi y

include s in
theorem HistorySteps.test_measurable (hi : i ≤ n) (m : Measurable f) :
    Measurable (t.correctedTest α A ρ scale G i hi f) :=
  ((s.adjustment_measurable hi).exp.ennreal_ofReal.mul m).indicator
    (t.pathTests_measurable _ _ _)

theorem HistorySteps.demand_measurable (hi : i ≤ n) (m : Measurable f) :
    Measurable (s.demand i hi f) :=
  (s.test_measurable hi m).lintegral_kernel

theorem HistorySteps.demand_outside (hi : i ≤ n) {x : (t.level i).Links}
    (a : x ∉ (t.level i).good ρ (scale i)) :
    s.demand i hi f x = 0 := by
  refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
  filter_upwards [s.descend_fixed hi x] with p hp
  have e : p ∉ t.pathTests scale ρ i := fun j => a (hp ▸ j i le_rfl)
  rw [correctedTest,indicator_of_notMem e]

theorem HistorySteps.guarded_outside (hi : i < n) {x : (t.level i).Links}
    (a : (t.move i hi).P.block x ∉ (t.level (i+1)).good ρ (scale (i+1))) :
    s.demand i hi.le (t.guarded scale ρ i hi f) x = 0 := by
  refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
  filter_upwards [s.descend_fixed hi.le x] with p hp
  have e : t.extendPath i hi p ∉ t.pathTests scale ρ (i+1) := by
    rw [extendPath,hp,t.write_tests]
    exact fun q => a q.2
  by_cases q : p ∈ t.pathTests scale ρ i
  · rw [correctedTest,indicator_of_mem q,guarded,Function.comp_apply,indicator_of_notMem e,mul_zero]
  exact indicator_of_notMem q _

theorem corrected_write (hi : i < n) {p : t.Path} {y : (t.level (i+1)).Links}
    (g : y ∈ (t.level (i+1)).good ρ (scale (i+1)))
    (a : y ∈ (t.level (i+1)).good ρ ((t.move i hi).k * scale i))
    (q : (t.move i hi).P.block (p i) = y) :
    t.correctedTest α A ρ scale G (i+1) hi f (t.write (i+1) (y,p)) =
      historyExp ((t.level i).energy (G i) (scale i) (p i) +
        log ((t.move i hi).fullMass α A (scale i) (G i) y)) *
      t.correctedTest α A ρ scale G i hi.le (t.guarded scale ρ i hi f) p := by
  have e : t.extendPath i hi p = t.write (i+1) (y,p) := by rw [extendPath,q]
  have d := t.write_tests scale ρ p y
  by_cases b : p ∈ t.pathTests scale ρ i
  · have z := d.mpr ⟨b,g⟩
    rw [correctedTest,indicator_of_mem z,adjustment_write hi p a,historyExp_add,
      correctedTest,indicator_of_mem b,guarded,Function.comp_apply,e,indicator_of_mem z,mul_assoc]
  have z := mt (fun j => (d.mp j).1) b
  rw [correctedTest,indicator_of_notMem z,correctedTest,indicator_of_notMem b,mul_zero]

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
