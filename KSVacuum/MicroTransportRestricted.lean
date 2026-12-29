import KSVacuum.MicroTransportRate
import KSVacuum.MicroEulerInterior

/-!
# The complex characteristic restricts to the selected real subpaths
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

variable {ν : Charges N M}

theorem Near.lift_path (h : Near r A B ν) :
    post liftField (trajectory r A B ν) = orbit r (physicalInput A B ν) := by
  have d := h.solves.path.recover
  rw [h.solves.first] at d
  rw [d,post_position,h.lift_speed]
  rfl

omit [NeZero N] [NeZero M] in
theorem weights_scale (a : I) : weights ((a:ℝ)^2 • ν) = ((a:ℝ):ℂ)^2 • weights ν := by
  funext j
  simp only [weights,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]

theorem Near.lift_track (h : Near r A B ν) (a : I) :
    track r (physicalInput A B ν) a =
      physicalInput A (trajectory r A B ν a) ((a:ℝ)^2 • ν) := by
  rw [track_apply,← h.lift_path,post_apply,physicalInput,physicalInput,weights_scale]

theorem Interior.compose_track (h : Interior r A B ν) (a b : I) :
    track r (track r (physicalInput A B ν) a) b = track r (physicalInput A B ν) (a*b) := by
  rw [h.toNear.lift_track,(h.near_along a).lift_track,h.toNear.lift_track,
    (h.toNear.subpath a (h.near_along a)).1,segment_apply]
  congr 1
  change (b:ℝ)^2 • (a:ℝ)^2 • ν = ((a:ℝ)*(b:ℝ))^2 • ν
  rw [smul_smul,mul_pow,mul_comm]

end KSVacuum.Physical.MicroEuler
