import KSVacuum.ScalarAction
import KSVacuum.GaugeHamiltonian

/-!
# First-order invariant multipliers act on both form domains
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector}
open Scalar


def shiftedScalar (hn : 0 < N) (i : Generator N) (f : Scalar N) (t : ℝ) : Scalar N :=
  ⟨f ∘ shift hn i t, f.continuous.comp (continuous_const.mul continuous_id)⟩

theorem shiftedScalar_zero (i : Generator N) (f : Scalar N) : shiftedScalar hn i f 0 = f := by
  ext U
  change f (shift hn i 0 U) = _
  rw [shift_zero]

theorem action_orbit (i : Generator N) (f : Scalar N) (v : Hilbert N) (t : ℝ) :
    orbit hn i (action f v) t = action (shiftedScalar hn i f t) (orbit hn i v t) := by
  apply Lp.ext
  refine ((orbit_ae hn i _ t).trans
    ((shift_preserves hn i t).quasiMeasurePreserving.ae_eq_comp (value f v))).trans ?_
  filter_upwards [orbit_ae hn i v t,value (shiftedScalar hn i f t) (orbit hn i v t)]
    with U a b
  rw [b,a]
  rfl

structure Symbol (hn : 0 < N) where
  f : Scalar N
  d : Generator N → Scalar N
  gauge : ∀ g U, f (transform hn g U) = f U
  reg : ∀ i, HasDerivAt (shiftedScalar hn i f) (d i) 0

namespace Symbol
variable (s : Symbol hn)

theorem equivariant (v : Hilbert N) (g : Gauge N) :
    pull hn g (action s.f v) = action s.f (pull hn g v) := by
  apply Lp.ext
  refine ((pull_ae hn g _).trans
    ((transform_preserves hn g).quasiMeasurePreserving.ae_eq_comp (value s.f v))).trans ?_
  filter_upwards [pull_ae hn g v,value s.f (pull hn g v)] with U a b
  rw [b,a,Function.comp_apply,s.gauge]
  rfl

theorem orbit_rule (v : States hn j) (i : Generator N) :
    HasDerivAt (orbit hn i (action s.f v.val))
      (action s.f (partialD hn j i v) + action (s.d i) v.val) 0 := by
  have e := ContinuousLinearMap.hasDerivAt_of_bilinear (B := bilinear N)
    (fun _ => s.reg i) (fun _ => (smooth v i).hasDerivAt)
  rw [shiftedScalar_zero,orbit_zero] at e
  rw [show orbit hn i (action s.f v.val) =
    fun t => action (shiftedScalar hn i s.f t) (orbit hn i v.val t) from funext (action_orbit _ _ _)]
  exact e

def apply (v : States hn j) : States hn j :=
  ⟨action s.f v.val,by
    have h : action s.f v.val ∈ sobolev hn := fun i => (s.orbit_rule v i).differentiableAt
    cases j with
    | full => exact h
    | physical =>
      exact ⟨h,fun g => (s.equivariant _ g).trans (congrArg (action s.f) (fixed v g))⟩⟩

theorem rule (v : States hn j) (i : Generator N) :
    partialD hn j i (s.apply v) =
      action s.f (partialD hn j i v) + action (s.d i) v.val :=
  (s.orbit_rule v i).deriv

theorem real {v : States hn j} (hv : IsReal v) : IsReal (s.apply v) := by
  change ∀ᵐ U ∂law N, conj (action s.f v.val U) = action s.f v.val U
  filter_upwards [value s.f v.val,hv] with U a b
  rw [a,map_mul,Complex.conj_ofReal,b]

end Symbol
end KSVacuum.Physical
