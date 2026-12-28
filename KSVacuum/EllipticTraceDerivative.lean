import KSVacuum.EllipticTraceIntegral

/-!
# The derivative of spatial flux is the oriented electric circulation
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k r m N : ℕ} [NeZero N] [NeZero m]
variable {B R α c t H : ℝ} {z y : Site N} {v : Nodes N} {M : Nodes N →ₗ[ℂ] Nodes m}
variable {P Q U V : Slice N} {a : Fin 3}
open MeasureTheory Hessian
variable {g f : AxisMap k} {D : Readback k N m}
variable {j l : Site m} {Z : Finset (Site N)}

omit [NeZero m] in
theorem forward_east (v : Nodes m) (j : Site m) :
    difference 1 0 m v j = v (j+east m) - v j := by
  change node m (difference 1 0 m v) j.1 j.2 = _
  rw [difference_node,show j+east m = (j.1+1,j.2) by ext <;> simp [east]]
  simp [gradient,cdx]
  rfl

omit [NeZero m] in
theorem forward_north (v : Nodes m) (j : Site m) :
    difference 1 1 m v j = v (j+north m) - v j := by
  change node m (difference 1 1 m v) j.1 j.2 = _
  rw [difference_node,show j+north m = (j.1,j.2+1) by ext <;> simp [north]]
  simp [gradient,cdy]
  rfl

theorem forward_commutes (v : Nodes m) :
    difference 1 0 m (difference 1 1 m v) = difference 1 1 m (difference 1 0 m v) := by
  exact sub_eq_zero.mp (curl_gradient 1 v)

namespace Readback

variable (D : Readback k N m)

def electricRing (c t : ℝ) (Q U : Slice N) :=
  difference 1 0 m (D.edge 1 (slabVelocity k c t 1 Q U)) -
  difference 1 1 m (D.edge 0 (slabVelocity k c t 0 Q U))

theorem spatial_deriv (c t : ℝ) (Q U : Slice N) :
    HasDerivAt (fun s => D.spatialFace k c s Q U) (D.electricRing c t Q U) t := by
  have a := (apply_deriv (difference 1 0 m) (D.link_deriv k c t 1 Q U)).sub
    (apply_deriv (difference 1 1 m) (D.link_deriv k c t 0 Q U))
  rw [map_add,map_add,D.edge_gradient (by decide : (1:Fin 3) ≠ 2),
    D.edge_gradient (by decide : (0:Fin 3) ≠ 2),forward_commutes,add_sub_add_right_eq_sub] at a
  exact a

theorem spatial_deriv_at (c t : ℝ) (Q U : Slice N) (j : Site m) :
    HasDerivAt (fun s => D.spatialFace k c s Q U j) (D.electricRing c t Q U j) t :=
  apply_deriv (evaluate j) (D.spatial_deriv c t Q U)

theorem edge_continuous (c : ℝ) (a : Fin 3) (Q U : Slice N) :
    Continuous (fun t => D.edge a (slabVelocity k c t a Q U)) :=
  (D.edge a).continuous_of_finiteDimensional.comp (velocity_continuous ..)

theorem ring_continuous (c : ℝ) (Q U : Slice N) (j : Site m) :
    Continuous (fun t => D.electricRing c t Q U j) :=
  (evaluate j).continuous_of_finiteDimensional.comp
    (((difference 1 0 m).continuous_of_finiteDimensional.comp (D.edge_continuous c 1 Q U)).sub
      ((difference 1 1 m).continuous_of_finiteDimensional.comp (D.edge_continuous c 0 Q U)))

end Readback

end KSVacuum.Uneven.Slab.Elliptic
