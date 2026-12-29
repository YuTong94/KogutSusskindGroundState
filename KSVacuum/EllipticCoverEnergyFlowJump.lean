import KSVacuum.EllipticCoverEnergyFlowTrace

/-!
# The magnetic boundary pairing at the two ends of a slab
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

variable (k : ℕ) {c t : ℝ} (X Y : Fields₂)

def tangentPair (X Y : Fields₂) := ⟪X 0,Y 0⟫_ℂ + ⟪X 1,Y 1⟫_ℂ

def upper (k : ℕ) (X : Fields₂) : Fields₂ :=
  ![X 0 + electricX axes k X, X 1 + electricY axes k X, X 2]

theorem upper_curl :
    magnetic axes k (upper k X) = move axes.time (magnetic axes k X) := by
  change grad k axes.x (X 1 + electricY axes k X) - grad k axes.y (X 0 + electricX axes k X) = _
  simp only [electricX,electricY,magnetic,grad_add,grad_sub,moved_grad,map_sub]
  rw [PeriodicGrid.Forms.mixed axes.x axes.y k (X 2)]
  abel

theorem plates (hc : 0 < c) :
    move (-axes.time) (finalPlate axes k c X) + initialPlate axes k c X =
      panel axes k c (magnetic axes k X) := by
  have m (V : Signal Energy.Lattice 2) : move (-axes.time) (move axes.time V) = V := by
    apply lp.ext
    funext z
    simp [move_at]
  rw [finalPlate,initialPlate,panel,sides,map_add,← move_lift axes k hc (A := fun _ => 2)
    (fun n => by norm_num),← move_lift axes k hc Spectrum.sign_bound,m,two_smul,map_add]
  abel

theorem pair_left (c : ℝ) :
    tangentPair X (initial axes k c Y) =
      ⟪X 0,electricX axes k Y⟫_ℂ + ⟪X 1,electricY axes k Y⟫_ℂ -
        ⟪magnetic axes k X,initialPlate axes k c Y⟫_ℂ := by
  simp [tangentPair,initial,magnetic,inner_add_right,inner_sub_right,inner_sub_left,grad_left]
  ring

theorem pair_right (c : ℝ) :
    tangentPair X (terminal axes k c Y) =
      ⟪X 0,electricX axes k Y⟫_ℂ + ⟪X 1,electricY axes k Y⟫_ℂ +
        ⟪magnetic axes k X,finalPlate axes k c Y⟫_ℂ := by
  simp [tangentPair,terminal,magnetic,inner_add_right,inner_sub_right,inner_sub_left,grad_left]
  ring

theorem boundary_pair (hc : 0 < c) :
    (c:ℂ)⁻¹ * (tangentPair (upper k X) (terminal axes k c Y) -
      tangentPair X (initial axes k c Y)) = Energy.work X (operator axes k c Y) := by
  rw [pair_left,pair_right,upper_curl,move_left,green,← plates k Y hc]
  congr 1
  simp [upper,inner_add_left,inner_add_right]
  ring

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
