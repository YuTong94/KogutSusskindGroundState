import KSVacuum.MicroTransportDimension
import KSVacuum.MicroTransportAlgebra

/-!
# The geometric and recursive sources with the time powers removed
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}

abbrev Rows (N M : ℕ) := ℕ → Source N M

def firstSource (r : ℝ) : Source N M :=
  fun x => ((dimension N M:ℂ) - divergenceC r x) / 2

def rowSource (j : ℕ) (b : Rows N M) : Source N M :=
  fun x => (lapC (b j) x + ∑ i ∈ range (j+1), pairC (b i) (b (j-i)) x) / 2

theorem first_zero (u : Short r) (X : State N M) : firstSource r (stateData X X 0) = 0 := by
  rw [firstSource,divergence_diag u,sub_self,zero_div]

theorem divergence_real (r : ℝ) : RealSource r (divergenceC (N := N) (M := M) r) :=
  RealSource.sum fun e _ => RealSource.sum fun i _ => (momentumC_real r e i).angular e i

theorem first_real (r : ℝ) : RealSource r (firstSource (N := N) (M := M) r) :=
  ((RealSource.const r (dimension N M)).sub (divergence_real r)).half

theorem row_real (j : ℕ) {b : Rows N M} (h : ∀ i ≤ j, RealSource r (b i)) :
    RealSource r (rowSource j b) := by
  apply RealSource.half
  refine (h j le_rfl).lap.add (RealSource.sum ?_)
  intro i a
  exact (h i (Nat.le_of_lt_succ (mem_range.mp a))).pair (h _ (Nat.sub_le ..))

theorem row_congr (j : ℕ) {b c : Rows N M} (h : ∀ i ≤ j, b i = c i) :
    rowSource j b = rowSource j c := by
  funext y
  rw [rowSource,rowSource,h j le_rfl]
  congr 2
  exact sum_congr rfl fun i a => by
    rw [h i (Nat.le_of_lt_succ (mem_range.mp a)),h _ (Nat.sub_le ..)]

end KSVacuum.Physical.MicroEuler
