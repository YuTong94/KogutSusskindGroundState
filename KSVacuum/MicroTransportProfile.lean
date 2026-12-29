import KSVacuum.MicroTransportDirections

/-!
# Angular and time derivatives after restoring the powers of physical time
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

def profile (j : ℕ) (f : Source N M) (X : State N M) (s : ℝ) (Y : State N M) :=
  s^j * (f (stateData X Y s)).re

def profiles (r : ℝ) (X : State N M) (j : ℕ) := profile j (coeff r j) X

variable (q : RealSource r f) (h : Tube r s X Y)
include q h

theorem profile_angular (j : ℕ) (e : SpatialEdge N M) (i : Fin 3) :
    angular e i (profile j f X s) Y = s^j * (angularC e i f (stateData X Y s)).re := by
  rw [← angularC_re (q h).1]
  exact deriv_const_mul_field (s^j)

theorem profile_twice (j : ℕ) (e : SpatialEdge N M) (i : Fin 3) :
    angular e i (angular e i (profile j f X s)) Y =
      s^j * (angularC e i (angularC e i f) (stateData X Y s)).re := by
  rw [← profile_angular (q.angular e i) h]
  unfold angular
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [h.turn e i] with t ht
  exact profile_angular q ht j e i

theorem time_component :
    HasDerivAt (fun t => (f (stateData X Y t)).re)
      (fderiv ℂ f (stateData X Y s) (timeVector N M s)).re s := by
  have d := ((q h).1.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    (d.comp_hasDerivAt s (state_time_deriv X Y s))

theorem profile_time (j : ℕ) :
    s * deriv (fun t => profile j f X t Y) s =
      s^j * (s*(fderiv ℂ f (stateData X Y s) (timeVector N M s)).re +
        (j:ℝ)*(f (stateData X Y s)).re) := by
  have k : s * ((j:ℝ)*s^(j-1)) = (j:ℝ)*s^j := by
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_one,pow_succ]
      ring
  have d := (hasDerivAt_pow j s).mul (time_component q h)
  change s * deriv ((fun t : ℝ => t^j) * (fun t => (f (stateData X Y t)).re)) s = _
  rw [d.deriv]
  linear_combination (f (stateData X Y s)).re * k

end KSVacuum.Physical.MicroEuler
