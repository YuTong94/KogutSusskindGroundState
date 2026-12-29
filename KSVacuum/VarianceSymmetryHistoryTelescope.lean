import KSVacuum.VarianceSymmetryHistoryRatio

/-!
# Exact summation of all logarithmic errors in the reference ratio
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

/-- The logarithmic remainder of one full-cube integral. -/
def stepError (t : GridRun X Y c B β n) (α A ρ : ℝ) (scale : ℕ → ℝ)
    (G : ℕ → Entries) (scalar : ℕ → ℝ) (i : ℕ) (p : t.Path) :=
  if hi : i < n then (t.move i hi).cubeLog α A ρ (scale i) (G i) (p (i+1)) -
    (scalar i - (t.level (i+1)).energy (G (i+1)) (scale (i+1)) (p (i+1))) else 0

def ratioError (t : GridRun X Y c B β n) (α A ρ : ℝ) (scale : ℕ → ℝ)
    (G : ℕ → Entries) (scalar : ℕ → ℝ) (φ : (t.level 0).Links → ℝ≥0∞)
    (R : ℝ) (i : ℕ) (p : t.Path) :=
  (t.level 0).errorLog (G 0) (scale 0) R φ (p 0) +
    ∑ j ∈ Finset.range i, t.stepError α A ρ scale G scalar j p

theorem adjustment_energy (hi : i ≤ n) (p : t.Path) :
    log (φ (p 0)).toReal + t.adjustment α A ρ scale G i hi p =
      (R + ∑ j ∈ Finset.range i, scalar j) - (t.level i).energy (G i) (scale i) (p i) +
      t.ratioError α A ρ scale G scalar φ R i p := by
  induction i with
  | zero =>
    rw [adjustment,ratioError,GridLevel.errorLog,sum_range_zero,sum_range_zero]
    ring
  | succ i ih =>
    have w := ih (Nat.le_of_succ_le hi)
    rw [ratioError] at w
    rw [adjustment,ratioError,sum_range_succ,sum_range_succ,stepError,dite_eq_left (show i < n from hi)]
    linarith

include s m in
theorem HistorySteps.ratioError_measurable (hi : i ≤ n) :
    Measurable (t.ratioError α A ρ scale G scalar φ R i) := by
  let e := fun p : t.Path => log (φ (p 0)).toReal + t.adjustment α A ρ scale G i hi p -
    ((R + ∑ j ∈ Finset.range i, scalar j) - (t.level i).energy (G i) (scale i) (p i))
  have d : t.ratioError α A ρ scale G scalar φ R i = e := by
    funext p
    dsimp only [e]
    rw [adjustment_energy (R := R) (scalar := scalar),add_sub_cancel_left]
  rw [d]
  exact (((m.comp (measurable_pi_apply 0)).ennreal_toReal.log).add
    (s.adjustment_measurable hi)).sub (measurable_const.sub
      (((t.level i).energy_measurable _ _).comp (measurable_pi_apply i)))

variable (a : ∀ x ∈ (t.level 0).good ρ (scale 0), φ x ≠ ⊤ ∧ 0 < (φ x).toReal ∧
    |log (φ x).toReal - (R - (t.level 0).energy (G 0) (scale 0) x)| ≤ E)
include s a

theorem HistorySteps.ratioError_bound (hi : i ≤ n) {p : t.Path}
    (d : p ∈ t.pathTests scale ρ i) :
    |t.ratioError α A ρ scale G scalar φ R i p| ≤
      E + ∑ j ∈ Finset.range i, GridMove.expense (t.level j) (scale j) (price j) := by
  refine (abs_add_le _ _).trans (add_le_add (a _ (d 0 (Nat.zero_le i))).2.2
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)))
  have h : j+1 ≤ i := mem_range.mp hj
  have q : j < n := h.trans hi
  have v := d (j+1) h
  rw [s.spacing j q] at v
  rw [stepError,dite_eq_left q,s.spacing j q,GridMove.cubeLog_of_mem v]
  exact (s.step j q).fullMass_log v

theorem HistorySteps.ratio_exact (hi : i ≤ n) {p : t.Path}
    (d : p ∈ t.pathTests scale ρ i) :
    t.pathRatio α A ρ scale G φ i hi p =
      historyExp ((R + ∑ j ∈ Finset.range i, scalar j) - (t.level i).energy (G i) (scale i) (p i) +
        t.ratioError α A ρ scale G scalar φ R i p) ∧
    |t.ratioError α A ρ scale G scalar φ R i p| ≤
      E + ∑ j ∈ Finset.range i, GridMove.expense (t.level j) (scale j) (price j) := by
  refine ⟨?_,s.ratioError_bound a hi d⟩
  obtain ⟨v,w,_⟩ := a _ (d 0 (Nat.zero_le i))
  rw [pathRatio,← adjustment_energy hi p,historyExp_add,historyExp_log v w,mul_comm]

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
