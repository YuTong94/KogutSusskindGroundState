import KSVacuum.EllipticConnectedFaces

/-!
# The two intermediate face readbacks cancel all vertex connector terms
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

namespace Readback
variable (J : Readback r N m)

def withOffset (a : Fin 3) (u : Nodes m) (v : Fields N) :=
  J.link a v - difference 1 a m u

def withTimeOffset (u v : Nodes m) (Q : Slice N) :=
  J.get false false (component 2 N Q.field) - (v-u)

theorem cancel_space (k : ℕ) (c t : ℝ) (Q U : Slice N) (u : Nodes m) :
    difference 1 0 m (J.withOffset 1 u (path k c t Q U)) -
    difference 1 1 m (J.withOffset 0 u (path k c t Q U)) = J.spatialFace k c t Q U := by
  rw [withOffset,withOffset,map_sub,map_sub,forward_commutes,sub_sub_sub_cancel_right,
    spatialFace]

theorem cancel_time (k : ℕ) (c R t : ℝ) (a : Fin 3) (Q U : Slice N) (u v : Nodes m) :
    J.withOffset a v (path k c (t+R) Q U) - J.withOffset a u (path k c t Q U) -
      difference 1 a m (J.withTimeOffset u v Q) = J.temporalFace k c R t a Q U := by
  rw [withOffset,withOffset,withTimeOffset,map_sub,map_sub,temporalFace]
  abel

end Readback

end KSVacuum.Uneven.Slab.Elliptic
