import KSVacuum.MicroTransportEquation
import KSVacuum.MicroTransportPrimitive

/-!
# Integrated solutions of the transport equations in the scaled variables
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {r : ℝ} {x : Input N M}
variable {f : Source N M} (k : Characteristic r x) (d : ∀ t, ContDiffAt ℂ ∞ f (track r x t))
include k d

theorem Characteristic.initial_equation :
    transportOp r 0 (initialCoeff r f) x = f x - f (x.1,x.1,0) := by
  have j : ∀ a : I, (a:ℝ)^0 • initialCoeff r f (track r x a) =
      primitive (regularized r f x) a := by
    intro a
    rw [pow_zero,one_smul,k.first_primitive d]
  rw [k.equation (initialCoeff_smooth k.small k.domain d) 0 j]
  have b := regularized_identity k.small k.domain d 1
  rw [track_finish k.small k.domain,show ((1:I):ℝ) = 1 from rfl,one_smul] at b
  exact b

theorem Characteristic.next_equation (j : ℕ) :
    transportOp r (j+1) (nextCoeff r j f) x = f x := by
  rw [k.equation (nextCoeff_smooth k.small k.domain d j) (j+1) (k.next_primitive d j),
    timesL_apply,transported_apply d,track_finish k.small k.domain]
  simp [clockPow]

end KSVacuum.Physical.MicroEuler
