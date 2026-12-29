import KSVacuum.MicroEulerRescale
import KSVacuum.MicroEulerPhysical

/-!
# Scaling of the radial term, the magnetic acceleration and the endpoint problem
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ}

variable {A B : RealField N M} {p w : RealPath N M} {ν : Charges N M}

theorem incident_scale (a : ℝ) (u : RealField N M) (e : SpatialEdge N M) :
    incident (a • ν) u e = a • incident ν u e := by
  simp only [incident,Pi.smul_apply,smul_add,smul_smul,smul_eq_mul]

theorem radial_scale (a : ℝ) (u v : RealField N M) (e : SpatialEdge N M) :
    radial (a^2 • ν) u (a • v) e = a^2 * radial ν u v e := by
  simp only [radial,incident_scale,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

theorem ambient_scale (a : ℝ) (u v : RealField N M) (e : SpatialEdge N M) :
    ambient (a^2 • ν) u (a • v) e = a^2 • ambient ν u v e := by
  rw [ambient,radial_scale,incident_scale,ambient,smul_sub,smul_smul]

variable [NeZero N] [NeZero M]

theorem rescale_force (a : I) :
    realForce ((a:ℝ)^2 • ν) (segment a p) ((a:ℝ) • segment a w) =
      (a:ℝ) • (a:ℝ) • segment a (realForce ν p w) := by
  apply ContinuousMap.ext
  intro t
  funext e
  rw [realForce_apply,segment_apply,_root_.smul_apply,segment_apply,ambient_scale,
    _root_.smul_apply,_root_.smul_apply,segment_apply,Pi.smul_apply,Pi.smul_apply,
    realForce_apply,smul_smul,sq]

theorem Solves.segment_solves (h : Solves A B (realForce ν) p w) (a : I) :
    Solves A (p a) (realForce ((a:ℝ)^2 • ν)) (segment a p) ((a:ℝ) • segment a w) := by
  refine ⟨?_,?_,h.path.segment_rate a,?_⟩
  · rw [segment_apply,mul_zero,h.first]
  · rw [segment_apply,mul_one]
  rw [rescale_force]
  exact (h.equation.segment_rate a).scale _

end KSVacuum.Physical.MicroEuler
