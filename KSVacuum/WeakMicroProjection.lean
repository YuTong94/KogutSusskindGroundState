import KSVacuum.WeakMicroSlab
import KSVacuum.WeakMicroForce

/-!
# Projection of the spatial curl and its force onto each colour
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Physical Physical.MicroEuler PW.Micro Haar.Forest.Rect.TreeChart

variable {N M : ℕ} [NeZero N] (a : Fin 3) {A : Links}

def projection (N : ℕ) (a : Fin 3) : Links →ₗ[ℝ] Plane N N where
  toFun := plane a
  map_add' A B := by funext e; simp [plane]
  map_smul' t A := by funext e; simp [plane,Complex.real_smul]

omit [NeZero N] in
theorem periodic_at {E : Type} {A : Site → E} (h : Periodic N A)
    (hn : 0 < N) {u v : Site} (e : Coordinates.index hn u = Coordinates.index hn v) :
    A u = A v := by
  rw [← h.restrict hn u,← h.restrict hn v]
  exact congrArg (A ∘ liftSite) e

theorem point_add {E : Type} {B : Site → E} (h : Periodic N B)
    (u : SpatialSite N N) (i : Axis) :
    B (point (u+spatialStep i)) = B (move (point u) i 1) :=
  periodic_at h (NeZero.pos N) (point_step _ u i)

theorem point_sub {E : Type} {B : Site → E} (h : Periodic N B)
    (u : SpatialSite N N) (i : Axis) :
    B (point (u-spatialStep i)) = B (move (point u) i (-1)) := by
  apply periodic_at h (NeZero.pos N)
  cases i <;> simp [Coordinates.index,← Haar.Forest.Rect.Slices.coord_cast,point,spatialStep,
    move,sub_eq_add_neg]

theorem plane_curl (hp : Periodic N A) (u : SpatialSite N N) :
    planeCurl (plane a A) u = (Twisted.coord a (curl A (point u)) : ℂ) := by
  simp only [planeCurl,plane,point_add hp,curl,fwd,component,map_sub,Complex.ofReal_sub]
  abel

theorem plane_force (hp : Periodic N A) (c : ℝ) (e : SpatialEdge N N) :
    curlForce c (plane a A) e = plane a (c^2 • force A) e := by
  rcases e with ⟨u,i⟩
  cases i <;> simp only [curlForce,plane_curl a hp,point_sub (curl_periodic hp),
    plane,Pi.smul_apply,force,LinearMap.coe_mk,AddHom.coe_mk,Hodge.back,map_smul,
    map_sub,Complex.ofReal_sub,Complex.real_smul,
    smul_eq_mul,Complex.ofReal_mul,neg_sub]

end KSVacuum.Weak.Gaussian.Micro
