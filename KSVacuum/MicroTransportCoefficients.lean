import KSVacuum.MicroTransportSources

/-!
# Construction of every transport coefficient by a finite recursion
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

def seriesTable (r : ℝ) : ℕ → Rows N M
  | 0 => fun _ => initialCoeff r (firstSource r)
  | j+1 => fun i => if i ≤ j then seriesTable r j i
    else nextCoeff r j (rowSource j (seriesTable r j))

def coeff (r : ℝ) : Rows N M := fun j => seriesTable r j j

theorem seriesTable_real (r : ℝ) (j i : ℕ) :
    RealSource r (seriesTable (N := N) (M := M) r j i) := by
  induction j generalizing i with
  | zero => exact (first_real r).initial
  | succ j ih =>
    simp only [seriesTable]
    split
    · exact ih _
    exact (row_real j (fun i _ => ih i)).next j

theorem coeff_real (r : ℝ) (j : ℕ) :
    RealSource r (coeff (N := N) (M := M) r j) := seriesTable_real r j j

theorem series_stable (r : ℝ) (j i : ℕ) (h : i ≤ j) :
    seriesTable (N := N) (M := M) r j i = coeff r i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j h ih => simp only [seriesTable,ite_eq_left h,ih]

theorem coeff_zero (r : ℝ) :
    coeff (N := N) (M := M) r 0 = initialCoeff r (firstSource r) := rfl

theorem coeff_succ (r : ℝ) (j : ℕ) :
    coeff (N := N) (M := M) r (j+1) = nextCoeff r j (rowSource j (coeff r)) := by
  change seriesTable (N := N) (M := M) r (j+1) (j+1) = _
  simp only [seriesTable,ite_eq_right (Nat.not_succ_le_self j),row_congr j (series_stable r j)]

end KSVacuum.Physical.MicroEuler
