import KSVacuum.MicroCovarianceDivergence
import KSVacuum.MicroCovarianceCharacteristic
import KSVacuum.MicroLocalPhysical

/-!
# The stationary transport recursion preserves the transformed source at each link
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace FrameShift

variable (R : FrameShift N M)
variable {r s : ℝ} {X Y : State N M}

variable (e : SpatialEdge N M)

theorem first (r : ℝ) : R.Covariant r (edgeFirst r (R.edge e)) (edgeFirst r e) := by
  have j := R.divergence e (momentumC_real r (R.edge e)) (momentumC_real r e)
    (R.covector e r)
  intro s X Y h
  simp only [edgeFirst,j h]

theorem row (j : ℕ)
    (k : ∀ i ≤ j, R.Covariant r (coeff r i) (coeff r i)) :
    R.Covariant r (edgeRow j (coeff r) (R.edge e)) (edgeRow j (coeff r) e) := by
  have a := R.laplacian e (coeff_real r j) (coeff_real r j) (k j le_rfl)
  have b (i : ℕ) (h : i ∈ range (j+1)) :=
    R.gradient e (coeff_real r i) (coeff_real r i) (k i (Nat.le_of_lt_succ (mem_range.mp h)))
      (coeff_real r (j-i)) (coeff_real r (j-i)) (k _ (Nat.sub_le ..))
  intro s X Y h
  unfold edgeRow
  have y := a h
  have z := sum_congr (s₁ := range (j+1)) rfl fun i hi => b i hi h
  exact congrArg (fun u : ℂ => u/2) (congrArg₂ (·+·) y z)

theorem edges (r : ℝ) (j : ℕ) :
    R.Covariant r (coeff r j) (coeff r j) ∧
      ∀ e, R.Covariant r (edgeCoeff r j (R.edge e)) (edgeCoeff r j e) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have a (e : SpatialEdge N M) :
        R.Covariant r (edgeCoeff r j (R.edge e)) (edgeCoeff r j e) := by
      cases j with
      | zero =>
        exact (R.first e r).initial (edgeFirst_real r (R.edge e)) (edgeFirst_real r e)
      | succ j =>
        have k : ∀ i ≤ j, R.Covariant r (coeff r i) (coeff r i) :=
          fun i hi => (ih i (Nat.lt_succ_of_le hi)).1
        exact (R.row e j k).next (edgeRow_real r j (R.edge e)) (edgeRow_real r j e) j
    refine ⟨?_,a⟩
    intro s X Y h
    rw [← edgeCoeff_sum h,← edgeCoeff_sum (R.tube h),← Equiv.sum_comp R.edge
      (fun f => edgeCoeff r j f (stateData X Y s))]
    exact sum_congr rfl fun f _ => a f h

theorem profile (h : Tube r s X Y) (j : ℕ) (x : SpatialSite N M) :
    rootProfile r (R.act X) j s (R.act Y) x = rootProfile r X j s Y (x+R.shift) := by
  unfold rootProfile MicroEuler.profile
  refine sum_congr rfl fun i _ => ?_
  rw [← (R.edges r j).2 (x,i) h]
  rfl

end FrameShift

end KSVacuum.Physical.MicroEuler
