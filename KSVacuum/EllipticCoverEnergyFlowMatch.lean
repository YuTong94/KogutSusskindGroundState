import KSVacuum.EllipticCoverEnergyFlowInitial

/-!
# The periodized cover evolution is exactly the finite Fourier arc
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
variable (hc : 0 < c) (t : ℝ)
omit [NeZero N] [NeZero M]
include hc

theorem arc_eq :
    let S := track h q k c X
    let d := -(τ:Fin T)
    observe h q τ (inside (rectFrame T N M) k c t X) = onArc k c (S d) (S (d-1)) t := by
  dsimp only
  rw [(plane_evolves h q τ k X c).unique t,(onArc_evolves k c _ _).unique t,inside,start,
    plane_initial h q τ k X hc]

theorem arc_at (a : Fin 3) (x y : ℤ) :
    let S := track h q k c X
    let d := -(τ:Fin T)
    inside (rectFrame T N M) k c t X a (τ,x,y) =
      onArc k c (S d) (S (d-1)) t a (x,y) := by
  dsimp only
  rw [← arc_eq h q τ k X hc t]
  exact congrFun (congrFun (view_slice h q τ (inside (rectFrame T N M) k c t X a)) x) y |>.symm

theorem cover_arc [NeZero N] [NeZero M] (U : VectorField Energy.Lattice 1)
    (a : Fin 3) (x y : ℤ) :
    let S := track h q k c (descend (Energy.quotient T N M) U)
    let d := -(τ:Fin T)
    fold (Energy.quotient T N M) (inside axes k c t U a) (τ,x,y) =
      onArc k c (S d) (S (d-1)) t a (x,y) := by
  dsimp only
  rw [← arc_at h q τ k _ hc t]
  exact congrArg (fun X : VectorField (Rect T N M) 2 => X a (τ,x,y))
    (descend_inside (Energy.quotient T N M) axes k U hc t)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
