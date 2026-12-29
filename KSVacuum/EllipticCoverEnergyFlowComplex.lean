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

variable (k : ℕ) (c t : ℝ) (X Y : Fields₂) (r : ℂ)

theorem initial_sub :
    initial axes k c (X-Y) = initial axes k c X - initial axes k c Y := by
  have z : initialPlate axes k c (X-Y) = initialPlate axes k c X - initialPlate axes k c Y := by
    simp only [initialPlate,magnetic_sub,map_sub]
    abel
  funext i
  fin_cases i <;> simp [initial,x_sub,y_sub,magnetic_sub,z,grad_sub] <;> abel

theorem initial_smul :
    initial axes k c (r • X) = r • initial axes k c X := by
  have m : magnetic axes k (r • X) = r • magnetic axes k X := by
    simp only [magnetic,Pi.smul_apply,Energy.grad_smul,smul_sub]
  have z : initialPlate axes k c (r • X) = r • initialPlate axes k c X := by
    simp only [initialPlate,m,map_smul,smul_add]
  funext i
  fin_cases i <;>
    simp [initial,m,z,electricX,electricY,Energy.grad_smul,smul_sub,smul_add]

theorem generator_smul :
    generator axes k c (r • X) = r • generator axes k c X := by
  funext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [Pi.smul_apply,generator_x,generator_x,Pi.smul_apply,Energy.grad_smul,smul_comm]
  · rw [Pi.smul_apply,generator_y,generator_y,Pi.smul_apply,Energy.grad_smul,smul_comm]
  simp only [Pi.smul_apply,generator_mag,magnetic,Energy.grad_smul,smul_sub]

theorem inside_smul :
    inside axes k c t (r • X) = r • inside axes k c t X := by
  let P : Fields₂ →L[ℝ] Fields₂ := r • ContinuousLinearMap.id ℝ _
  have h := (inside_deriv axes k c X).intertwine (B := generator (p := 2) axes k c)
    P (fun V => (generator_smul k c V r).symm)
  have a : r • inside axes k c t X =
      solution (generator axes k c) (r • inside axes k c 0 X) t := h.unique t
  rw [a,inside,inside,start,initial_smul]

def insideMap : Fields₂ →ₗ[ℂ] Fields₂ where
  toFun := inside axes k c t
  map_add' X Y := by
    have u := initial_sub k c (X+Y) Y
    rw [add_sub_cancel_right] at u
    rw [inside,inside,inside,solution,solution,solution,sub_eq_iff_eq_add.mp u.symm,map_add]
  map_smul' r X := inside_smul k c t X r

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
