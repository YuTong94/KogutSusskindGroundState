import KSVacuum.MicroLocalFinite

/-!
# The marked sources give an exact decomposition at physical endpoints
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

theorem edgeFirst_real (r : ℝ) (e : SpatialEdge N M) : RealSource r (edgeFirst r e) := by
  have a : RealSource r (fun _ : Input N M => (3:ℂ)) := by
    simpa using (RealSource.const (N := N) (M := M) r 3)
  exact (a.sub (RealSource.sum fun i _ => (momentumC_real r e i).angular e i)).half

theorem edgeRow_real (r : ℝ) (j : ℕ) (e : SpatialEdge N M) :
    RealSource r (edgeRow j (coeff r) e) :=
  ((RealSource.sum (fun i _ => ((coeff_real r j).angular e i).angular e i)).add
    (RealSource.sum fun u _ => RealSource.sum fun i _ =>
      ((coeff_real r u).angular e i).mul ((coeff_real r (j-u)).angular e i))).half

theorem edgeCoeff_real (r : ℝ) (j : ℕ) (e : SpatialEdge N M) :
    RealSource r (edgeCoeff r j e) := by
  cases j with
  | zero => exact (edgeFirst_real r e).initial
  | succ j => exact (edgeRow_real r j e).next j

theorem edgeCoeff_sum (h : Tube r s X Y) (j : ℕ) :
    ∑ e, edgeCoeff r j e (stateData X Y s) = coeff r j (stateData X Y s) := by
  cases j with
  | zero =>
    simp only [edgeCoeff,coeff_zero,← edgeFirst_sum]
    exact (initialCoeff_sum (fun e => (edgeFirst_real r e).along h)).symm
  | succ j =>
    simp only [edgeCoeff,coeff_succ,← edgeRow_sum]
    exact (nextCoeff_sum (fun e => (edgeRow_real r j e).along h) j).symm

theorem rootProfile_sum (h : Tube r s X Y) (j : ℕ) :
    ∑ a, rootProfile r X j s Y a = profiles r X j s Y := by
  unfold rootProfile profiles profile
  rw [← edgeCoeff_sum h j,Complex.re_sum,Finset.mul_sum]
  exact (Fintype.sum_prod_type (fun e : SpatialEdge N M =>
    s^j * (edgeCoeff r j e (stateData X Y s)).re)).symm

end KSVacuum.Physical.MicroEuler
