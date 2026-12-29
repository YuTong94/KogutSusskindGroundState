import KSVacuum.EllipticCoverEnergyFlowCirculations

/-!
# The right endpoint magnetic and electric traces in any periodic quotient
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

section
variable {G : Type} [AddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  (e : Frame G) (k : ℕ) (c t : ℝ) (X : VectorField G p) (a : Fin 3)

def finalPlate (e : Frame G) (k : ℕ) (c : ℝ) (X : VectorField G p) :=
  lift e k c (fun _ => 2) (move e.time (magnetic e k X)) +
    lift e k c Spectrum.sign (magnetic e k X)

def terminal (e : Frame G) (k : ℕ) (c : ℝ) (X : VectorField G p) : VectorField G p :=
  let Z := finalPlate e k c X
  ![electricX e k X - grad k (-e.y) Z, electricY e k X + grad k (-e.x) Z,
    move e.time (magnetic e k X)]

end

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
  (P : G →+ H) (e : Frame G) (k : ℕ) {c : ℝ} (X : VectorField G 1)

theorem fold_final (hc : 0 < c) :
    fold P (finalPlate e k c X) = finalPlate (Energy.image P e) k c (descend P X) := by
  rw [finalPlate,map_add,fold_lift P e _ k hc (A := fun _ => 2) (fun n => by norm_num),
    fold_lift P e _ k hc Spectrum.sign_bound,fold_move,fold_magnetic]
  rfl

theorem descend_terminal (hc : 0 < c) :
    descend P (terminal e k c X) = terminal (Energy.image P e) k c (descend P X) := by
  funext i
  change fold P (terminal e k c X i) = _
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · change fold P (electricX e k X - grad k (-e.y) (finalPlate e k c X)) = _
    rw [map_sub,fold_x,fold_grad,map_neg,fold_final P e k X hc]
    rfl
  · change fold P (electricY e k X + grad k (-e.x) (finalPlate e k c X)) = _
    rw [map_add,fold_y,fold_grad,map_neg,fold_final P e k X hc]
    rfl
  change fold P (move e.time (magnetic e k X)) = _
  rw [fold_move,fold_magnetic]
  rfl

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
