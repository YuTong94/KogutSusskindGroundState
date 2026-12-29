import KSVacuum.RootedJetGridRun
import KSVacuum.RootedJetGridWitness

/-!
# Uniform transport for every subinterval of an actual rectangular run
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
variable (p : 0 < α) (b : 0 ≤ A) (sz : t.Fits α A l) (a : l ≤ n)
  (v : 0 < μ) (q : μ ≤ β/2/2/2) (z : rowBase (PeriodicGrid.cost29 B β) μ ≤ C) (u : 9 ≤ C)

namespace GridRun
include p b sz a

theorem span (e : i < j) (d : j ≤ l) :
    (t.level i).Witness (t.level j) ((t.ladder α A).span i j e) := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ e).elim
  | succ j ih =>
    have w : j < n := lt_of_lt_of_le d a
    have r := sz j w d
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with h|h
    · subst i
      rw [CoverLadder.span_one,step_eq t w]
      exact (t.move j w).witness p b r
    · rw [CoverLadder.span_succ _ h,step_eq t w]
      exact (t.move j w).extend p b r (ih h (Nat.le_of_lt d))

include v q z u in
theorem uniform : (t.ladder α A).Uniform C μ l :=
  fun _ _ e d => (t.span p b sz a e d).control v q z u

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
