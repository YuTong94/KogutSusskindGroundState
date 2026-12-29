import KSVacuum.EllipticCoverEnergyPairing

/-!
# Variational descent onto a quotient of the integer grid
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

variable {H : Type} [AddCommGroup H] [DecidableEq H] (P : Lattice →+ H)
  {c : ℝ} {g f : AxisMap k} {X W : VectorField Lattice 1}

theorem descended_work (hc : 0 < c) (v : elastic k c (flat X) = -pull g f (flat W))
    (Z : VectorField H 2) (u : read g f (inflate P Z) = 0) :
    work Z (operator (image P axes) k c (descend P X)) = 0 := by
  rw [← descend_operator P axes k X hc]
  refine sum_eq_zero fun i _ => ?_
  exact test P (operator axes k c X) W Z u ((flat_operator X k hc).trans v) i

theorem descended_minimum (hc : 0 < c) (v : elastic k c (flat X) = -pull g f (flat W))
    (Y : VectorField H 2)
    (u : read g f (inflate P Y) = read g f (inflate P (descend P X))) :
    let A := action (image P axes) k c
    A (descend P X) ≤ A Y ∧
    (A Y ≤ A (descend P X) → EqualFaces (image P axes) k Y (descend P X)) := by
  apply minimum _ _ hc
  apply descended_work P hc v
  change read g f (inflate P Y - inflate P (descend P X)) = 0
  rw [read_sub,u,sub_self]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
