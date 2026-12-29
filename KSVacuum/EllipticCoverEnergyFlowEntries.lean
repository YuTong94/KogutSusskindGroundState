import KSVacuum.EllipticCoverEnergyFlowSums

/-!
# Entry estimates for all minimizing cover responses in the actual half-open geometry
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
variable {G H : AxisMap r} (z : CompleteGrid g f c B α)
    (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α) (s : Level k r R)
    (p : Testable G H) (i l d : ℤ)
include z hc e w s p

theorem Pulse.space (q : Pulse g f c j X) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖spatialRead G H k c R t X i l 0 0 d‖ ≤ spacePrice B α * R^2 * loss R *
      exp (-(α/2/2) * distance k ((d,G.t i,H.t l) - shiftByRoot g f j)) := by
  rcases j with ⟨τ,a,x,y⟩
  obtain ⟨g',f',u,v,m,⟨D⟩⟩ := z x y a
  rw [spatialRead,q.scan_eq u v m hc D]
  exact space_decay D.control hc e w s ht i l (-g.t x) (-f.t y) (d-τ) p

theorem Pulse.time (q : Pulse g f c j X) (hi : a ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    ‖temporalRead G H k c R t X a i l 0 0 d‖ ≤ timePrice B α * R^2 *
      exp (-(α/2/2) * distance k ((d,G.t i,H.t l) - shiftByRoot g f j)) := by
  rcases j with ⟨τ,a₁,x,y⟩
  obtain ⟨g',f',u,v,m,⟨D⟩⟩ := z x y a₁
  have b := time_decay D.control hc e w s i l (-g.t x) (-f.t y) (d-τ) p hi ht hr
  simp only [temporalRead,lineRead,q.scan_eq u v m hc D] at *
  exact b

omit z hc e w s p in
theorem Row.mono {v : Energy.Lattice} {γ K J : ℝ} {F : Index → ℂ}
    (a : Row v γ K F) (p : K ≤ J) : Row v γ J F := ⟨a.1,a.2.trans p⟩

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
