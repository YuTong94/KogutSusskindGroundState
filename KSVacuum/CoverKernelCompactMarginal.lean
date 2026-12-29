import KSVacuum.CoverKernelCompactRetain
import KSVacuum.BandStep

/-!
# Exact intermediate laws and restricted transitions of the descending history
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open ProbabilityTheory Set
open scoped ProbabilityTheory

namespace GridRun
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β : ℝ}
  {i j : ℕ} {scale : ℕ → ℝ} {ρ : ℝ}
variable {t : GridRun X Y c B β n} {α A : ℝ} {G : ℕ → Entries}
  {scalar price : ℕ → ℝ}
  (s : t.HistorySteps α A ρ scale G scalar price)
namespace HistorySteps

/-- The actual field at level i, retaining every successful test made on
the way down from terminal Haar. No restriction is divided out. -/
def lawAt (i : ℕ) : Measure (t.level i).Links :=
  ((s.referencePath n le_rfl).restrict (t.interval scale ρ i n)).map (fun q => q i)

instance finite_lawAt (i : ℕ) : IsFiniteMeasure (s.lawAt i) := by
  unfold lawAt
  infer_instance

theorem supported (hi : i ≤ n) :
    ∀ᵐ x ∂s.lawAt i, x ∈ (t.level i).good ρ (scale i) := by
  apply (ae_map_iff (measurable_pi_apply i).aemeasurable
    ((t.level i).good_closed ρ (scale i)).measurableSet).mpr
  filter_upwards [ae_restrict_mem (t.interval_measurable scale ρ i n)] with q h
  exact h i le_rfl hi

theorem test {f : (t.level i).Links → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ x, f x ∂s.lawAt i) =
      ∫⁻ y, ∫⁻ q, t.observe scale ρ i n f q ∂s.descend n le_rfl y ∂(t.level n).haar := by
  rw [lawAt,lintegral_map m (measurable_pi_apply i),
    ← lintegral_indicator (t.interval_measurable scale ρ i n)]
  exact s.referencePath_test le_rfl (observe_measurable _ m)

theorem terminal :
    s.lawAt n = (t.level n).haar.restrict ((t.level n).good ρ (scale n)) := by
  ext B e
  rw [← lintegral_indicator_one e,← lintegral_indicator_one e,
    s.test (measurable_one.indicator e),
    ← lintegral_indicator ((t.level n).good_closed ρ (scale n)).measurableSet]
  exact lintegral_congr fun y => s.observe_top le_rfl y _

theorem next (hi : i < n) : s.lawAt i = s.retain hi ∘ₘ s.lawAt (i+1) := by
  ext B e
  have m : Measurable (B.indicator (1 : (t.level i).Links → ℝ≥0∞)) := measurable_one.indicator e
  rw [← lintegral_indicator_one e,← lintegral_indicator_one e,
    Measure.lintegral_bind (s.retain hi).aemeasurable m.aemeasurable,
    s.test m]
  refine Eq.trans ?_ (s.test (s.liftTest_measurable hi m)).symm
  exact lintegral_congr fun y => s.observe_reduce hi m hi le_rfl y

end HistorySteps
end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
