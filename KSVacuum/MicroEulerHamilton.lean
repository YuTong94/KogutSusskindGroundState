import KSVacuum.MicroEulerPrincipal
import KSVacuum.MicroEulerAngular

/-!
# The Hamilton–Jacobi identity for the short-time classical action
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

def energy (r s : ℝ) (X Y : State N M) :=
  principal r s (actual X) (actual Y)

def terminalSpeed (r s : ℝ) (X Y : State N M) :=
  tangent r (actual X) (actual Y) (uniform N M (s^2)) 1

variable (h : Near r (actual X) (actual Y) (uniform N M (s^2))) (u : Short r)
include h u

theorem Near.angular_energy (e : SpatialEdge N M) (i : Fin 3) :
    angular e i (energy r s X) Y =
      4*⟪terminalSpeed r s X Y e,Atlas.gen i * actual Y e⟫ / s := by
  have z := h.field_deriv u (vary_zero Y e i) (vary_deriv Y e i)
    (Eventually.of_forall fun t => actual_unit _)
  rw [momentum_at] at z
  exact z.deriv

theorem Near.end_orthogonal (e : SpatialEdge N M) :
    ⟪actual Y e,terminalSpeed r s X Y e⟫ = 0 := by
  have z := h.solves.path.orthogonal (h.sphere u) 1 e
  rw [h.solves.last] at z
  exact z

theorem Near.gradient_length :
    gradientPair (energy r s X) (energy r s X) Y =
      4 * mass (terminalSpeed r s X Y) / s^2 := by
  rw [gradientPair,mass,mul_sum,sum_div]
  refine sum_congr rfl fun e _ => ?_
  simp only [h.angular_energy u,← sq,div_pow]
  rw [← sum_div,axis_sum (actual_unit Y e) (h.end_orthogonal u e)]

theorem hamilton_jacobi (p : 0 < s) :
    deriv (fun t => energy r t X Y) s +
      1/2 * gradientPair (energy r s X) (energy r s X) Y = spatialPotential Y := by
  rw [h.gradient_length u]
  have j := (h.time_deriv u p).deriv
  change deriv (fun t => energy r t X Y) s = spatialPotential Y -
    2 * mass (terminalSpeed r s X Y) / s^2 at j
  rw [j]
  ring

end KSVacuum.Physical.MicroEuler
