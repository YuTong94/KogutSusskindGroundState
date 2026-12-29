import KSVacuum.MicroTransportProfile

/-!
# Assign each transport source and coefficient to its last marked link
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

def edgeFirst (r : ℝ) (e : SpatialEdge N M) : Source N M :=
  fun x => (3 - ∑ i, angularC e i (momentumC r e i) x) / 2

def edgeRow (j : ℕ) (b : Rows N M) (e : SpatialEdge N M) : Source N M :=
  fun x => ((∑ i, angularC e i (angularC e i (b j)) x) +
    ∑ u ∈ range (j+1), ∑ i, angularC e i (b u) x * angularC e i (b (j-u)) x) / 2

def edgeCoeff (r : ℝ) : ℕ → SpatialEdge N M → Source N M
  | 0, e => initialCoeff r (edgeFirst r e)
  | j+1, e => nextCoeff r j (edgeRow j (coeff r) e)

def rootProfile (r : ℝ) (A : State N M) (j : ℕ) (c : ℝ) (B : State N M)
    (a : SpatialSite N M) : ℝ :=
  ∑ i : Axis, profile j (edgeCoeff r j (a,i)) A c B

theorem edgeFirst_sum (r : ℝ) :
    (fun x => ∑ e, edgeFirst r e x) = firstSource (N := N) (M := M) r := by
  funext x
  simp [edgeFirst,← Finset.sum_div,Finset.sum_sub_distrib,firstSource,dimension,
    divergenceC,mul_comm]

theorem edgeRow_sum (j : ℕ) (b : Rows N M) :
    (fun x => ∑ e, edgeRow j b e x) = rowSource j b := by
  funext x
  simp only [edgeRow,← Finset.sum_div,Finset.sum_add_distrib,rowSource,lapC,pairC]
  rw [sum_comm (s := univ) (t := range (j+1))]

end KSVacuum.Physical.MicroEuler
