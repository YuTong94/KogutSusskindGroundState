import KSVacuum.MicroEulerGeometry
import KSVacuum.MicroEulerPhysical
import KSVacuum.MicroEulerPerturbation

/-!
# Real solution on the sphere and its perturbation relative to the free problem
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {A B : RealField N M} {s : Charges N M} {r : ℝ}
  (h : Near r A B s)
include h

theorem Near.sphere (a : Short r) (t : I) (e : SpatialEdge N M) :
    ‖trajectory r A B s t e‖ = 1 :=
  h.solves.sphere h.first a h.speed h.last h.weight.le t e

theorem Near.free : Near r A B 0 :=
  ⟨h.small,h.first,h.last,h.close,by rw [norm_zero]; exact pow_pos h.small.pos 2⟩

theorem Near.velocity_error :
    ‖tangent r A B s - tangent r A B 0‖ ≤
      ‖projectQ‖ * (4 * (magneticPrice outer * ‖s‖)) := by
  have j := speed_perturb (A := liftField A) (B := liftField B) (ν := weights s)
    h.small h.domain.1.le h.domain.2.1.le h.domain.2.2.le
  rw [weights_norm] at j
  have e : weights (0 : Charges N M) = 0 := by ext; simp [weights]
  unfold tangent motion physicalInput
  dsimp only
  rw [e,← map_sub]
  exact (path_drop _).trans (mul_le_mul_of_nonneg_left j (norm_nonneg projectQ))

theorem Near.path_error (t : I) :
    ‖trajectory r A B s t - trajectory r A B 0 t‖ ≤
      2 * (‖projectQ‖ * (4 * (magneticPrice outer * ‖s‖))) * (t:ℝ) * (1-t) := by
  have d := h.solves
  have e := h.free.solves
  refine (d.path.compare e.path (d.first.trans e.first.symm) (d.last.trans e.last.symm) t).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.velocity_error zero_le_two) t.2.1) (sub_nonneg.mpr t.2.2)

end KSVacuum.Physical.MicroEuler
