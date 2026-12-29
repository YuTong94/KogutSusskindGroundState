import KSVacuum.EllipticCoverEnergyDescent

/-!
# The periodized field and force obey the quotient elastic equation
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

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
  (P : G →+ H) (e : Frame G) {a c : ℝ} (u : Signal G 1) (k : ℕ)
variable (X : VectorField G 1)

def descend : VectorField H 2 := fun i => fold P (X i)

theorem fold_grad (z : G) : fold P (grad k z u) = grad k (P z) (fold P u) := by
  rw [grad,map_smul,map_sub,fold_move]
  rfl

theorem fold_magnetic :
    fold P (magnetic e k X) = magnetic (image P e) k (descend P X) := by
  rw [magnetic,map_sub,fold_grad,fold_grad]
  rfl

theorem fold_x : fold P (electricX e k X) = electricX (image P e) k (descend P X) := by
  rw [electricX,map_sub,map_sub,fold_move,fold_grad]
  rfl

theorem fold_y : fold P (electricY e k X) = electricY (image P e) k (descend P X) := by
  rw [electricY,map_sub,map_sub,fold_move,fold_grad]
  rfl

theorem descend_operator (hc : 0 < c) :
    descend P (operator e k c X) = operator (image P e) k c (descend P X) := by
  funext i
  change fold P ((c:ℂ)⁻¹ • numerator e k c X i) =
    (c:ℂ)⁻¹ • numerator (image P e) k c (descend P X) i
  rw [map_smul]
  congr 1
  fin_cases i
  · change fold P (move (-e.time) (electricX e k X) - electricX e k X -
      grad k (-e.y) (panel e k c (magnetic e k X))) = _
    rw [map_sub,map_sub,fold_move,fold_grad,map_neg,map_neg,fold_x,fold_panel P e _ k hc,fold_magnetic]
    rfl
  · change fold P (move (-e.time) (electricY e k X) - electricY e k X +
      grad k (-e.x) (panel e k c (magnetic e k X))) = _
    rw [map_add,map_sub,fold_move,fold_grad,map_neg,map_neg,fold_y,fold_panel P e _ k hc,fold_magnetic]
    rfl
  change fold P (-(grad k (-e.x) (electricX e k X) + grad k (-e.y) (electricY e k X))) = _
  rw [map_neg,map_add,fold_grad,fold_grad,map_neg,map_neg,fold_x,fold_y]
  rfl

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
