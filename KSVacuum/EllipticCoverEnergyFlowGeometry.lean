import KSVacuum.EllipticCoverEnergyFlowAttainment

/-!
# The cover distance from the actual half-open cell to a source link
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
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}

def cellAt (g f : AxisMap k) (v : Energy.Lattice) : Energy.Lattice :=
  (v.1,g.cell v.2.1,f.cell v.2.2)

def rootDist (v : Energy.Lattice) (z : Index) :=
  radius (v.2.1-z.2.2.1) (v.2.2-z.2.2.2) + (v.1-z.1).natAbs

theorem gap_nat (g : AxisMap k) (x y : ℤ) :
    k * (x-y).natAbs ≤ (g.t x - g.t y).natAbs := by
  rcases le_total x y with h|h
  · have w := knot_gap g x (x-y).natAbs
    rw [show x+((x-y).natAbs:ℤ) = y by omega,← Nat.cast_mul] at w
    omega
  have w := knot_gap g y (x-y).natAbs
  rw [show y+((x-y).natAbs:ℤ) = x by omega,← Nat.cast_mul] at w
  omega

theorem axis_dist (g : AxisMap k) (x i : ℤ) :
    k * (g.cell x - i).natAbs ≤ (x - g.t i).natAbs + 2*k := by
  have h := gap_nat g (g.cell x) i
  have a := g.cell_spec x
  have b := (g.span (g.cell x)).2
  omega

theorem cell_dist (g f : AxisMap k) (v : Energy.Lattice) (z : Index) :
    rootDist (cellAt g f v) z ≤ distance k (v - shiftByRoot g f z) + 2 := by
  rcases v with ⟨τ,x,y⟩
  rcases z with ⟨d,a,i,j⟩
  have p : 0 < (k:ℝ) := by have := g.large; positivity
  have h := axis_dist g x i
  have q := axis_dist f y j
  have w : radius (g.cell x-i) (f.cell y-j) ≤ radius (x-g.t i) (y-f.t j) / k + 2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ p,sub_mul,sub_le_iff_le_add,mul_comm _ (k:ℝ)]
    unfold radius
    exact_mod_cast (show k * max (g.cell x-i).natAbs (f.cell y-j).natAbs ≤
      max (x-g.t i).natAbs (y-f.t j).natAbs + 2*k by rw [max_def (g.cell x-i).natAbs]; split <;> omega)
  change radius (g.cell x-i) (f.cell y-j) + (τ-d).natAbs ≤
    radius (x-g.t i) (y-f.t j) / k + (τ-d).natAbs + 2
  linarith

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
