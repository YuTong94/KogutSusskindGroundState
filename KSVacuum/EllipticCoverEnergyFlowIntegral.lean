import KSVacuum.EllipticCoverEnergyFlowRows

/-!
# Time integration of the first-order equations in the space of lattice fields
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

variable {G : Type} [AddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  (e : Frame G) (k : ℕ) (c t : ℝ) (X : VectorField G p) (a : Fin 3)

theorem continuous_inside : Continuous (fun t => inside e k c t X) :=
  continuous_iff_continuousAt.mpr fun t => (inside_deriv e k c X t).continuousAt

theorem continuous_component : Continuous (fun t => inside e k c t X a) :=
  (continuous_apply a).comp (continuous_inside e k c X)

def integral (e : Frame G) (k : ℕ) (c t : ℝ) (X : VectorField G p) (a : Fin 3) :=
  ∫ w in (0:ℝ)..t, inside e k c w X a

theorem integral_deriv : HasDerivAt (fun s => integral e k c s X a) (inside e k c t X a) t := by
  have h := continuous_component e k c X a
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem curl_integral :
    magnetic e k (integral e k c t X) = inside e k c t X 2 - magnetic e k X := by
  let h : VectorField G p →L[ℂ] Signal G p :=
    (partialOp k e.x).comp (axis 1) - (partialOp k e.y).comp (axis 0)
  have r (t : ℝ) : HasDerivAt (fun w => inside e k c w X 2) (h (inside e k c t X)) t :=
    hasDerivAt_pi.mp (inside_deriv e k c X t) 2
  have d := continuous_inside e k c X
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => r s) ((h.continuous.comp d).intervalIntegrable _ _)
  have w : (∫ s in (0:ℝ)..t, inside e k c s X) = integral e k c t X := by
    funext i
    exact ((axis i).intervalIntegral_comp_comm (μ := MeasureTheory.volume) (d.intervalIntegrable 0 t)).symm
  have q : inside e k c 0 X 2 = magnetic e k X := by rw [inside,start]; rfl
  rw [h.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (d.intervalIntegrable 0 t),w,q] at z
  exact z

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
