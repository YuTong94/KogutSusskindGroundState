import KSVacuum.MicroTransportProfile

/-!
# The product Laplacian and gradient pairing in the characteristic coordinates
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

variable (q : RealSource r f) (h : Tube r s X Y)
include q h

theorem profile_lap (j : ℕ) :
    fieldLap (profile j f X s) Y = s^j * (lapC f (stateData X Y s)).re := by
  simp only [fieldLap,Barrier.lapAt_diff,lapC,Complex.re_sum,mul_sum]
  exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => profile_twice q h j e i

theorem profile_pair (d : RealSource r g) (j k : ℕ) :
    Barrier.pairing (profile j f X s) (profile k g X s) Y =
      s^(j+k) * (pairC f g (stateData X Y s)).re := by
  simp only [Barrier.pairing,Barrier.pairAt,pairC,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
  change angular e i (profile j f X s) Y * angular e i (profile k g X s) Y = _
  rw [profile_angular q h,profile_angular d h,Complex.mul_re,((q.angular e i) h).2,
    zero_mul,sub_zero,pow_add]
  ring

omit q in
theorem energy_twice (e : SpatialEdge N M) (i : Fin 3) :
    angular e i (angular e i (energy r s X)) Y =
      (angularC e i (momentumC r e i) (stateData X Y s)).re / s := by
  have a := ((momentumC_real r e i) h).1
  rw [← angularC_re a]
  unfold angular
  rw [← deriv_div_const]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [h.turn e i] with t ht
  change angular e i (energy r s X) (turnAt e i t Y) = _
  rw [ht.toNear.angular_energy h.short,momentumC_state ht.toNear,Complex.ofReal_re]

omit q in
theorem energy_lap :
    fieldLap (energy r s X) Y = (divergenceC r (stateData X Y s)).re / s := by
  simp only [fieldLap,Barrier.lapAt_diff,divergenceC,Complex.re_sum,sum_div]
  exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => energy_twice h e i

end KSVacuum.Physical.MicroEuler
