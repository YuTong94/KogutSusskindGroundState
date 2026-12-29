import KSVacuum.EllipticCoverEnergyFlowPulse

/-!
# Every minimizing cover representative has the same time-dependent electric and magnetic fields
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
variable (w : Based g g' x) (p : Based f f' y) (col : Exhaustion.Columns g' f')
  (hc : 0 < c) (D : Response g' f' c B α a)
include w p col hc

theorem attain (τ : ℤ) :
    Pulse g f c (τ,a,x,y) (reposition (-(τ,g.t x,f.t y)) (embed D.control.abs)) := by
  refine ⟨(center_iff w p).mp (by rw [undo]; exact D.constraint),fun Y r => ?_⟩
  have l := cover_minimum (X := embed D.control.abs) (V := embed D.summable)
    hc col D.forces (((center_iff w p).mpr r).trans D.constraint.symm)
  rw [moved_action _ _ hc,← moved_action _ _ hc (τ,g.t x,f.t y) Y]
  exact l.1

theorem Pulse.fields (h : Pulse g f c (τ,a,x,y) X) (t : ℝ) :
    reposition (τ,g.t x,f.t y) (inside axes k c t X) = inside axes k c t (embed D.control.abs) := by
  have l := cover_minimum (X := embed D.control.abs) (V := embed D.summable)
    hc col D.forces (((center_iff w p).mpr h.1).trans D.constraint.symm)
  rw [move_inside _ _ _ _ hc]
  apply same_inside _ _ (l.2 _)
  have u := h.2 _ (attain w p col hc D τ).1
  rw [moved_action _ _ hc] at u
  rw [moved_action _ _ hc]
  exact u

theorem Pulse.scan_eq (h : Pulse g f c (τ,a,x,y) X) (t : ℝ)
    (j : Fin 3) {s : ℕ} (G H : AxisMap s) (A C : Bool) (i l d : ℤ) :
    scan G H A C i l 0 0 d (inside axes k c t X j) =
      scan G H A C i l (-g.t x) (-f.t y) (d-τ) (inside axes k c t (pack D.control.abs) j) := by
  rw [← embed_scan G H k hc,← h.fields w p col hc D]
  have v (u v : ℤ) : reposition (τ,g.t x,f.t y) (inside axes k c t X) j
      (d-τ,u+ -g.t x,v+ -f.t y) = inside axes k c t X j (d,u,v) := by
    simp [reposition,move_at]
  simp only [scan,v,add_zero]

omit w p col in
theorem CompleteGrid.attained (z : CompleteGrid g f c B α) (j : Index) :
    ∃ X, Pulse g f c j X := by
  rcases j with ⟨d,a,x,y⟩
  obtain ⟨g',f',q,r,m,⟨U⟩⟩ := z x y a
  exact ⟨_,attain q r m hc U d⟩

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
