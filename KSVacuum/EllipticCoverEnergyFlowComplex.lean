import KSVacuum.EllipticCoverEnergyFlowSuperpose

/-!
# Complex linearity of the curvature evolution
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

variable {G : Type} [AddCommGroup G] (e : Frame G) (k : ℕ) (c t : ℝ) (X Y : VectorField G 2) (r : ℂ)

theorem initial_sub :
    initial e k c (X-Y) = initial e k c X - initial e k c Y := by
  have z : initialPlate e k c (X-Y) = initialPlate e k c X - initialPlate e k c Y := by
    simp only [initialPlate,magnetic_sub,map_sub]
    abel
  funext i
  fin_cases i <;> simp [initial,x_sub,y_sub,magnetic_sub,z,grad_sub] <;> abel

theorem initial_smul :
    initial e k c (r • X) = r • initial e k c X := by
  have m : magnetic e k (r • X) = r • magnetic e k X := by
    simp only [magnetic,Pi.smul_apply,Energy.grad_smul,smul_sub]
  have z : initialPlate e k c (r • X) = r • initialPlate e k c X := by
    simp only [initialPlate,m,map_smul,smul_add]
  funext i
  fin_cases i <;>
    simp [initial,m,z,electricX,electricY,Energy.grad_smul,smul_sub,smul_add]

theorem generator_smul :
    generator e k c (r • X) = r • generator e k c X := by
  funext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [Pi.smul_apply,generator_x,generator_x,Pi.smul_apply,Energy.grad_smul,smul_comm]
  · rw [Pi.smul_apply,generator_y,generator_y,Pi.smul_apply,Energy.grad_smul,smul_comm]
  simp only [Pi.smul_apply,generator_mag,magnetic,Energy.grad_smul,smul_sub]

theorem inside_smul :
    inside e k c t (r • X) = r • inside e k c t X := by
  let P : VectorField G 2 →L[ℝ] VectorField G 2 := r • ContinuousLinearMap.id ℝ _
  have h := (inside_deriv e k c X).intertwine (B := generator (p := 2) e k c)
    P (fun V => (generator_smul e k c V r).symm)
  have a : r • inside e k c t X =
      solution (generator e k c) (r • inside e k c 0 X) t := h.unique t
  rw [a,inside,inside,start,initial_smul]

def frameMap : VectorField G 2 →ₗ[ℂ] VectorField G 2 where
  toFun := inside e k c t
  map_add' X Y := by
    have u := initial_sub e k c (X+Y) Y
    rw [add_sub_cancel_right] at u
    rw [inside,inside,inside,solution,solution,solution,sub_eq_iff_eq_add.mp u.symm,map_add]
  map_smul' r X := inside_smul e k c t X r

def insideMap : Fields₂ →ₗ[ℂ] Fields₂ := frameMap axes k c t

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
