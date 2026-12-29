import KSVacuum.MicroTransportProfile

/-!
# The transport vector field in the time and angular variables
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

def projectionSum (r s : ℝ) (X Y : State N M) (f : Source N M) : ℝ :=
  ∑ e, ∑ i, component r s X Y e i * (angularC e i f (stateData X Y s)).re

variable (h : Tube r s X Y)
include h

theorem Interior.real_operator (j : ℕ) (f : Source N M) :
    (transportOp r j f (stateData X Y s)).re =
      s * (fderiv ℂ f (stateData X Y s) (timeVector N M s)).re +
      projectionSum r s X Y f + (j:ℝ)*(f (stateData X Y s)).re := by
  rw [transportOp,h.expand_speed]
  simp only [_root_.map_add,_root_.map_sum,ContinuousLinearMap.map_smul_of_tower,
    Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.re_sum,projectionSum,angularC]

variable (q : RealSource r f) (p : 0 < s)
include q p

theorem profile_contraction (j : ℕ) :
    s * Barrier.pairing (energy r s X) (profile j f X s) Y =
      s^j * projectionSum r s X Y f := by
  simp only [Barrier.pairing,Barrier.pairAt,projectionSum,mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
  change s * (angular e i (energy r s X) Y * angular e i (profile j f X s) Y) = _
  rw [h.toNear.angular_energy h.short,profile_angular q h,component]
  field_simp

theorem profile_equation (j : ℕ) :
    s * (deriv (fun t => profile j f X t Y) s +
      Barrier.pairing (energy r s X) (profile j f X s) Y) =
      s^j * (transportOp r j f (stateData X Y s)).re := by
  rw [mul_add,profile_time q h,profile_contraction h q p,h.real_operator]
  ring

end KSVacuum.Physical.MicroEuler
