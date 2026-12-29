import KSVacuum.EllipticCoverEnergyFlowTime

/-!
# Restriction of the reconstructed link to every finite rectangular Fourier path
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

open PeriodicGrid Fin.CommRing
variable {T M : ℕ} [NeZero N] [NeZero M] [NeZero L] [NeZero T]
  (h : N ∣ L) (q : M ∣ L) (τ : ℤ) (k : ℕ) {c : ℝ}
  (X : VectorField (Rect T N M) 2)
variable {a : Fin 3} (ha : a ≠ 2)
omit [NeZero N] [NeZero M]

theorem plane_component (c : ℝ) (i : Fin 3) :
    view h q τ (X i) = component i L (track h q k c X (-(τ:Fin T))).field := by
  apply periodic_inj
  rw [view_slice]
  change planeAt (inflate (Energy.quotient T N M) X) τ i = _
  rw [track_repeat h q k X c,periodic_plane]

include ha

omit [NeZero T] [NeZero L] in
theorem plane_gradient (V : Signal (Rect T N M) 2) :
    view h q τ (grad k (direction (rectFrame T N M) a) V) = difference k a L (view h q τ V) := by
  apply periodic_inj
  rw [view_slice,← periodic_diff ha,view_slice]
  rcases show a = 0 ∨ a = 1 by omega with rfl|rfl
  · exact grad_x _ _ _ _
  exact grad_y _ _ _ _

theorem view_path (hc : 0 < c) (t : ℝ) :
    let S := track h q k c X
    let d := -(τ:Fin T)
    view h q τ (trajectory (rectFrame T N M) k c t X a) =
      component a L (path k c t (S d) (S (d-1))) := by
  let S := track h q k c X
  let d := -(τ:Fin T)
  let D := view h q τ (T := T)
  let e := rectFrame T N M
  let F := fun t => D (trajectory e k c t X a) - component a L (path k c t (S d) (S (d-1)))
  have r (u : ℝ) : D (inside e k c u X a) = slabVelocity k c u a (S d) (S (d-1)) := by
    have v := congrFun (arc_eq h q τ k X hc u) a
    rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;> exact v
  have w (u : ℝ) : HasDerivAt F 0 u := by
    have y := ((D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
      (trajectory_deriv e k c u X a ha)).fun_sub (apply_deriv (component a L)
        (path_deriv k c u (S d) (S (d-1))))
    change HasDerivAt F (D (inside e k c u X a + grad k (direction e a) (X 2)) -
      component a L (drift k c u (S d) (S (d-1)))) u at y
    rw [map_add,r,← path_velocity,plane_gradient h q τ k ha,plane_component h q τ k X c] at y
    exact (by convert y using 1; exact (sub_eq_zero.mpr (sub_add_cancel _ _)).symm)
  have a' := is_const_of_deriv_eq_zero (fun u => (w u).differentiableAt) (fun u => (w u).deriv) t 0
  dsimp only [F] at a'
  rw [trajectory_start,path_zero,plane_component h q τ k X c,sub_self] at a'
  exact sub_eq_zero.mp a'

theorem view_end (hc : 0 < c) :
    view h q τ (trajectory (rectFrame T N M) k c 1 X a) =
      view h q τ (move (rectFrame T N M).time (X a)) := by
  rw [view_path h q τ k X ha hc,path_one]
  have b : view h q τ (move (rectFrame T N M).time (X a)) = view h q (τ+1) (X a) := by
    apply periodic_inj
    rw [view_slice,view_slice,rectFrame,time_plus]
  rw [b,plane_component h q (τ+1) k X c,Int.cast_add,Int.cast_one,neg_add']

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
