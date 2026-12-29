import KSVacuum.EllipticCoverEnergyFlowArc

/-!
# Initial velocities from the two endpoint resolvents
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
variable (hc : 0 < c)
omit [NeZero N] [NeZero M]

theorem plane_plate (hc : 0 < c) :
    let S := track h q k c X
    let d := -(τ:Fin T)
    view h q τ (initialPlate (rectFrame T N M) k c X) =
      radial k L (slopeDamp c) (magneticCurl k L (S (d-1)).field) +
        radial k L (slopeCosh c) (magneticCurl k L (S d).field) := by
  apply periodic_inj
  rw [view_slice,initialPlate,slice_add,rectFrame,lift_slice _ k hc Spectrum.sign_bound,
    lift_slice _ k hc (A := fun _ => 2) (fun n => by norm_num),time_plus,mag_slice,
    mag_slice,track_repeat h q k X c,periodic_curl,periodic_curl,Int.cast_add,Int.cast_one,
    neg_add',Spectrum.periodic (Spectrum.damp_series hc) hc,
    Spectrum.periodic (Spectrum.cosh_series hc) hc]
  rfl

theorem plane_initial (hc : 0 < c) :
    let S := track h q k c X
    let d := -(τ:Fin T)
    observe h q τ (initial (rectFrame T N M) k c X) = onArc k c (S d) (S (d-1)) 0 := by
  dsimp only
  funext i
  let S := track h q k c X
  let d := -(τ:Fin T)
  let e := rectFrame T N M
  let Z := initialPlate e k c X
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · change view h q τ (electricX e k X + grad k (-e.y) Z) = slabVelocity k c 0 0 (S d) (S (d-1))
    rw [map_add,backward_y,← sub_eq_add_neg,slab_velocity_zero,plane_plate h q τ k X hc]
    congr 1
    apply periodic_inj
    unfold e
    rw [view_slice,rectFrame,x_slice,track_repeat h q k X c,periodic_flux _ (by decide : (0:Fin 3) ≠ 2)]
  · change view h q τ (electricY e k X - grad k (-e.x) Z) = slabVelocity k c 0 1 (S d) (S (d-1))
    rw [map_sub,backward_x,slab_velocity_zero,plane_plate h q τ k X hc]
    congr 1
    apply periodic_inj
    unfold e
    rw [view_slice,rectFrame,y_slice,track_repeat h q k X c,periodic_flux _ (by decide : (1:Fin 3) ≠ 2)]
  rw [onArc_zero]
  change view h q τ (magnetic e k X) = _
  apply periodic_inj
  unfold e
  rw [view_slice,rectFrame,mag_slice,track_repeat h q k X c,periodic_curl]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
