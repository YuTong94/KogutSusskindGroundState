import KSVacuum.EllipticCoverEnergyFlowEquation

/-!
# The slab equations as a bounded generator for the two electric components and magnetic curl
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}
variable {X Y : VectorField G p}
variable (e : Frame G) (k : ℕ) (c t : ℝ) (X : VectorField G p)

def partialOp (k : ℕ) (z : G) : Op G p :=
  (k:ℂ) • (move z - ContinuousLinearMap.id ℂ _)

def axis (a : Fin 3) : VectorField G p →L[ℂ] Signal G p :=
  ContinuousLinearMap.proj a

def generator (e : Frame G) (k : ℕ) (c : ℝ) : VectorField G p →L[ℝ] VectorField G p :=
  let S : VectorField G p →L[ℂ] VectorField G p := ContinuousLinearMap.pi
    ![-((c^2:ℝ):ℂ) • (partialOp k (-e.y)).comp (axis 2),
      ((c^2:ℝ):ℂ) • (partialOp k (-e.x)).comp (axis 2),
      (partialOp k e.x).comp (axis 1) - (partialOp k e.y).comp (axis 0)]
  S.restrictScalars ℝ

theorem generator_x :
    generator e k c X 0 = -((c^2:ℝ):ℂ) • grad k (-e.y) (X 2) := rfl

theorem generator_y :
    generator e k c X 1 = ((c^2:ℝ):ℂ) • grad k (-e.x) (X 2) := rfl

theorem generator_mag :
    generator e k c X 2 = magnetic e k X := rfl

def initialPlate (e : Frame G) (k : ℕ) (c : ℝ) (X : VectorField G p) :=
  lift e k c Spectrum.sign (move e.time (magnetic e k X)) +
    lift e k c (fun _ => 2) (magnetic e k X)

def initial (e : Frame G) (k : ℕ) (c : ℝ) (X : VectorField G p) : VectorField G p :=
  let Z := initialPlate e k c X
  ![electricX e k X + grad k (-e.y) Z, electricY e k X - grad k (-e.x) Z,
    magnetic e k X]

def inside (e : Frame G) (k : ℕ) (c t : ℝ) (X : VectorField G p) :=
  solution (generator e k c) (initial e k c X) t

theorem inside_deriv :
    Evolves (generator e k c) (fun s => inside e k c s X) := by
  unfold inside
  exact evolution _ _

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
