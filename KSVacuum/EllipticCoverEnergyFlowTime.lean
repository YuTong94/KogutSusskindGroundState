import KSVacuum.EllipticCoverEnergyFlowAngles

/-!
# The temporal circulation equals the integrated electric stencil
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

open PeriodicGrid.Forms
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)] {r : ℕ}
  (g f : AxisMap r) (x y τ : ℤ) (a b₀ : Bool) (U : Signal Energy.Lattice p)
  {R : ℝ} (s : Level k r R) (c t : ℝ) (X : VectorField Energy.Lattice p)
variable {i : Fin 3}

theorem side_deriv (hi : i ≠ 2) :
    let D := reading g f (decide (i=0)) (decide (i=1)) x y τ (p := p)
    HasDerivAt (fun w => side g f k c w X i τ x y)
      (lineRead g f k c t X i x y 0 0 τ + D (grad k (direction axes i) (X 2))) t := by
  let D := reading g f (decide (i=0)) (decide (i=1)) x y τ (p := p)
  have h := (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (trajectory_deriv axes k c t X i hi)
  dsimp only [lineRead]
  rw [← reading_scan,← map_add]
  exact h

theorem line_continuous (i : Fin 3) :
    Continuous (fun t => lineRead g f k c t X i x y 0 0 τ) := by
  simp only [lineRead,← reading_scan]
  exact (reading g f (decide (i=0)) (decide (i=1)) x y τ).continuous.comp
    (continuous_component axes k c X i)

include s in
theorem time_angle (hi : i ≠ 2) :
    temporalAngle g f k c R t X i x y τ = temporalRead g f k c R t X i x y 0 0 τ := by
  let D := reading g f (decide (i=0)) (decide (i=1)) x y τ (p := p)
  let z := D (grad k (direction axes i) (X 2))
  have v := line_continuous g f x y τ (k := k) c X i
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := t+R)
    (fun w _ => side_deriv g f x y τ (k := k) c w X hi)
    ((v.add (continuous_const (y := z))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (v.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,add_sub_cancel_left,← Complex.coe_smul,smul_eq_mul] at h
  rw [temporalAngle,← h,← time_gradient g f x y τ s X hi]
  exact add_sub_cancel_right _ _

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
