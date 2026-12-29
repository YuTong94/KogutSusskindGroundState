import KSVacuum.CoverKernelCompactObserve

/-!
# The full-cube reference kernel restricted to a passing child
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
variable (hi : i < n) {f : (t.level i).Links → ℝ≥0∞}

def retain (hi : i < n) : Kernel (t.level (i+1)).Links (t.level i).Links :=
  (s.step i hi).reference.restrict ((t.level i).good_closed ρ (scale i)).measurableSet

instance retain_finite (hi : i < n) : IsFiniteKernel (s.retain hi) := by
  unfold retain
  infer_instance

def liftTest (hi : i < n) (f : (t.level i).Links → ℝ≥0∞) (y : (t.level (i+1)).Links) :=
  ∫⁻ x, f x ∂s.retain hi y

theorem liftTest_measurable (m : Measurable f) : Measurable (s.liftTest hi f) :=
  m.lintegral_kernel

theorem liftTest_eq (f : (t.level i).Links → ℝ≥0∞) (y : (t.level (i+1)).Links) :
    s.liftTest hi f y =
      ∫⁻ x, ((t.level i).good ρ (scale i)).indicator f x ∂(s.step i hi).reference y := by
  rw [liftTest,retain,Kernel.lintegral_restrict,lintegral_indicator
    ((t.level i).good_closed ρ (scale i)).measurableSet]

theorem observe_reduce (m : Measurable f) (v : i < j) (hj : j ≤ n) (y : (t.level j).Links) :
    (∫⁻ q, t.observe scale ρ i j f q ∂s.descend j hj y) =
      ∫⁻ q, t.observe scale ρ (i+1) j (s.liftTest hi f) q ∂s.descend j hj y := by
  induction j with
  | zero => omega
  | succ j ih =>
    have l := Nat.le_of_lt_succ v
    obtain rfl|d := l.eq_or_lt
    · rw [s.observe_step le_rfl hj y m,s.observe_top hj y,Set.indicator]
      split
      · rw [s.liftTest_eq hi f]
        exact lintegral_congr fun x => s.observe_top (Nat.le_of_succ_le hj) x f
      rfl
    rw [s.observe_step l hj y m,s.observe_step d hj y (s.liftTest_measurable hi m)]
    split
    · exact lintegral_congr fun x => ih d (Nat.le_of_succ_le hj) x
    rfl

end HistorySteps
end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
