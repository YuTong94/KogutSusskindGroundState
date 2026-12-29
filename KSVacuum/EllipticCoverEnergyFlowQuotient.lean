import KSVacuum.EllipticCoverEnergyFlowGenerator

/-!
# Periodization of slab evolution for absolutely summable boundary data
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

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
  (P : G →+ H) (e : Frame G) (k : ℕ) {c : ℝ} (X : VectorField G 1)

def descendMap : VectorField G 1 →L[ℝ] VectorField H 2 :=
  (ContinuousLinearMap.pi fun i => (fold P).comp (axis i)).restrictScalars ℝ

theorem descend_generator (c : ℝ) :
    descend P (generator e k c X) = generator (image P e) k c (descend P X) := by
  funext i
  change fold P (generator e k c X i) = _
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [generator_x,map_smul,fold_grad,map_neg,generator_x]
    rfl
  · rw [generator_y,map_smul,fold_grad,map_neg,generator_y]
    rfl
  rw [generator_mag,fold_magnetic,generator_mag]

theorem fold_plate (hc : 0 < c) :
    fold P (initialPlate e k c X) = initialPlate (image P e) k c (descend P X) := by
  rw [initialPlate,map_add,fold_lift P e _ k hc Spectrum.sign_bound,
    fold_lift P e _ k hc (A := fun _ => 2) (fun n => by norm_num),
    fold_move,fold_magnetic]
  rfl

theorem descend_initial (hc : 0 < c) :
    descend P (initial e k c X) = initial (image P e) k c (descend P X) := by
  funext i
  change fold P (initial e k c X i) = _
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · change fold P (electricX e k X + grad k (-e.y) (initialPlate e k c X)) = _
    rw [map_add,fold_x,fold_grad,map_neg,fold_plate P e k X hc]
    rfl
  · change fold P (electricY e k X - grad k (-e.x) (initialPlate e k c X)) = _
    rw [map_sub,fold_y,fold_grad,map_neg,fold_plate P e k X hc]
    rfl
  exact fold_magnetic P e k X

theorem descend_inside (hc : 0 < c) (t : ℝ) :
    descend P (inside e k c t X) = inside (image P e) k c t (descend P X) := by
  have a : Evolves (generator (image P e) k c) (fun t => descend P (inside e k c t X)) :=
    (inside_deriv e k c X).intertwine (descendMap P) (fun x => descend_generator P e k x c)
  rw [a.unique t,inside,start,descend_initial P e k X hc]
  rfl

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
