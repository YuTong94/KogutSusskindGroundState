import KSVacuum.EllipticCoverEnergyFlowSeriesArc
import KSVacuum.EllipticPeriodicFormNormalization

/-!
# The periodized positive cover assignment is the rectangular cell action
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

open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
variable {T M l : ℕ} {g f g' f' : AxisMap k} {j : Index} {v : Energy.Lattice}
  {B c α γ J K t : ℝ} {a : Fin 3} {x y τ : ℤ}
  {X Y : VectorField (Rect T N M) 2}
variable [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l]
  (h : g.Repeats m N) (q : f.Repeats l M)
  (z : CompleteGrid g f c B α) (hc : 0 < c) (D : Responses g f c)
  (fam : Family g f m l N M c B α) (e : scale c ≤ B) (w : Rate B α)
  (U : Forms.Columns g f T m l N M c) (F : Data T m l)
variable [NeZero L] (d₁ : N ∣ L) (d₂ : M ∣ L) (v : Energy.Lattice) (i : Fin 3) (t : ℝ)

include d₁ d₂ z hc fam e w

theorem Responses.quotient_cell :
    D.value v (prescribed F) = U.assigned d₁ d₂ F (lowerCorner m l v) (-(v.1:Fin T)) := by
  rw [D.periodic_energy z hc fam e w U F v,Forms.Columns.assigned,U.evaluate]
  let x := lowerCorner m l v
  let S := track d₁ d₂ k c (U.lift F)
  let d := -(v.1:Fin T)
  change _ = (cellPair k c (tile g f N M L x) (S d) (S (d-1)) (S d) (S (d-1))).re
  rw [cellPair_self,Complex.ofReal_re,cellEnergy,one_div,inv_mul_eq_div]
  simp only [power_view fam.east.toRepeats fam.north.toRepeats hc d₁ d₂]
  rfl

include U in
theorem Responses.quotient_physical {A : RectPath d₁ d₂ k c X}
    (p : PeriodicGrid.Solves g f (prescribed F) A) :
    D.value v (prescribed F) =
      (A.path (-(v.1:Fin T))).localValue (tile g f N M L (lowerCorner m l v)) := by
  rw [D.quotient_cell z hc fam e w U F d₁ d₂,U.local_action _ _ _ _ _ hc p]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
