import KSVacuum.EllipticCoverEnergyFlowIntegral
import KSVacuum.EllipticPeriodicFormExact

/-!
# Reconstruction of the spatial link field with constant temporal density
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

def direction (e : Frame G) (a : Fin 3) := if a = 0 then e.x else e.y

def trajectory (e : Frame G) (k : ℕ) (c t : ℝ) (X : VectorField G p) : VectorField G p :=
  fun a => if a = 2 then X 2 else X a + integral e k c t X a + (t:ℂ) • grad k (direction e a) (X 2)

theorem trajectory_start : trajectory e k c 0 X = X := by
  funext i
  by_cases h : i = 2 <;> simp [trajectory,integral,h]

theorem trajectory_deriv (ha : a ≠ 2) :
    HasDerivAt (fun s => trajectory e k c s X a)
      (inside e k c t X a + grad k (direction e a) (X 2)) t := by
  simp only [trajectory,ite_eq_right ha]
  have r := (hasDerivAt_id' t).ofReal_comp.smul_const (grad k (direction e a) (X 2))
  rw [Complex.ofReal_one,one_smul] at r
  exact ((integral_deriv e k c t X a).const_add _).fun_add r

theorem grad_add (k : ℕ) (z : G) (U V : Signal G p) :
    grad k z (U+V) = grad k z U + grad k z V := by
  simp only [grad,map_add,smul_sub,smul_add]
  abel

theorem grad_smul (k : ℕ) (z : G) (a : ℂ) (U : Signal G p) :
    grad k z (a • U) = a • grad k z U := by
  rw [grad,grad,map_smul,← smul_sub,smul_comm]

theorem trajectory_curl :
    magnetic e k (trajectory e k c t X) = inside e k c t X 2 := by
  simp only [magnetic,trajectory,direction,one_ne_zero,↓reduceIte,grad_add,grad_smul,
    show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  rw [PeriodicGrid.Forms.mixed e.x e.y k (X 2)]
  rw [← sub_add_cancel (inside e k c t X 2) (magnetic e k X),← curl_integral]
  simp only [magnetic]
  abel

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
