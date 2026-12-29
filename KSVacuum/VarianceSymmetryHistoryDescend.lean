import KSVacuum.VarianceSymmetryHistoryKernel
import KSVacuum.VarianceSymmetryHistoryPath
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Full-cube histories descended from Haar fields at the terminal scale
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

/-- The child field, and then the path below it, are sampled before adjoining
the given parent. This retains even the nonregular fields in the sequence. -/
def HistorySteps.descend : ∀ i, i ≤ n → Kernel (t.level i).Links t.Path
  | 0, hi => Kernel.deterministic (t.record 0 hi) (t.record_measurable hi)
  | i+1, hi => Kernel.comp (Kernel.deterministic (t.write (i+1)) (t.write_measurable _))
      (Kernel.prod Kernel.id (Kernel.comp (descend i (Nat.le_of_succ_le hi))
        (s.step i hi).reference))

instance HistorySteps.descend_markov (hi : i ≤ n) : IsMarkovKernel (s.descend i hi) := by
  induction i with
  | zero =>
    rw [HistorySteps.descend]
    infer_instance
  | succ i ih =>
    let : IsMarkovKernel (s.descend i (Nat.le_of_succ_le hi)) := ih _
    rw [HistorySteps.descend]
    infer_instance

theorem HistorySteps.descend_zero (y : (t.level 0).Links) :
    (∫⁻ p, f p ∂s.descend 0 (Nat.zero_le n) y) = f (t.record 0 (Nat.zero_le n) y) := by
  rw [HistorySteps.descend,Kernel.lintegral_deterministic]

theorem HistorySteps.descend_next (hi : i < n) (y : (t.level (i+1)).Links) (m : Measurable f) :
    (∫⁻ p, f p ∂s.descend (i+1) hi y) =
      ∫⁻ x, ∫⁻ p, f (t.write (i+1) (y,p)) ∂s.descend i hi.le x
        ∂(s.step i hi).reference y := by
  rw [HistorySteps.descend,Kernel.lintegral_comp _ _ _ m]
  simp_rw [Kernel.lintegral_deterministic]
  have u : Measurable (fun z => f (t.write (i+1) z)) := m.comp (t.write_measurable _)
  have v : Measurable (fun p => f (t.write (i+1) (y,p))) := u.comp measurable_prodMk_left
  rw [Kernel.lintegral_prod _ _ _ u,Kernel.lintegral_id,Kernel.lintegral_comp _ _ _ v]

theorem HistorySteps.descend_fixed (hi : i ≤ n) (y : (t.level i).Links) :
    ∀ᵐ p ∂s.descend i hi y, p i = y := by
  have b : Measurable (fun p : t.Path => p i) := measurable_pi_apply i
  have d : MeasurableSet {p : t.Path | ¬ p i = y} := b (measurableSet_singleton y).compl
  rw [ae_iff,← lintegral_indicator_one d]
  cases i with
  | zero =>
    rw [s.descend_zero]
    have h : t.record 0 hi y ∉ {p : t.Path | ¬ p 0 = y} :=
      fun q => q (t.record_apply hi y le_rfl)
    exact indicator_of_notMem h _
  | succ i =>
    rw [s.descend_next hi y (measurable_one.indicator d)]
    have h (p : t.Path) : t.write (i+1) (y,p) ∉ {p : t.Path | ¬ p (i+1) = y} :=
      fun q => q (Function.update_self ..)
    simp only [indicator_of_notMem (h _),lintegral_zero]

def HistorySteps.referencePath (i : ℕ) (hi : i ≤ n) : Measure t.Path :=
  (t.level i).haar.bind (s.descend i hi)

instance HistorySteps.referencePath_probability (hi : i ≤ n) :
    IsProbabilityMeasure (s.referencePath i hi) := by
  constructor
  rw [HistorySteps.referencePath,Measure.bind_apply MeasurableSet.univ
    (s.descend i hi).aemeasurable]
  simp

theorem HistorySteps.referencePath_test (hi : i ≤ n) (m : Measurable f) :
    (∫⁻ p, f p ∂s.referencePath i hi) =
      ∫⁻ y, ∫⁻ p, f p ∂s.descend i hi y ∂(t.level i).haar :=
  Measure.lintegral_bind (s.descend i hi).aemeasurable m.aemeasurable

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
