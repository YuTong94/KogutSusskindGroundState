import KSVacuum.EllipticCoverEnergyFlowEquality

/-!
# Minimum over paths and over boundary data, with the same value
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
variable {G H : AxisMap r} (A : Path k c X)

def Path.Minimal (g f : AxisMap k) (j : Index) {X : Fields₂} (A : Path k c X) :=
  read g f (flat X) = impulse j ∧
    ∀ Y, read g f (flat Y) = impulse j → ∀ D : Path k c Y, A.value ≤ D.value

theorem Path.minimal_iff (hc : 0 < c) :
    A.Minimal g f j ↔ Pulse g f c j X ∧ A.value = Energy.action axes k c X := by
  constructor
  · rintro ⟨h,l⟩
    have z (Y) (u : read g f (flat Y) = impulse j) :
        A.value ≤ Energy.action axes k c Y := by
      rw [← optimal_value k Y hc]
      exact l Y u _
    exact ⟨⟨h,fun Y u => (A.lower hc).trans (z Y u)⟩,(z _ h).antisymm (A.lower hc)⟩
  rintro ⟨⟨h,l⟩,e⟩
  exact ⟨h,fun Y u D => e.le.trans ((l Y u).trans (D.lower hc))⟩

theorem Pulse.minimal (hc : 0 < c) (h : Pulse g f c j X) :
    (optimal k X hc).Minimal g f j :=
  ((optimal k X hc).minimal_iff hc).mpr ⟨h,optimal_value k X hc⟩

def Path.restored (t : ℝ) (i : Fin 3) :=
  A.field t i + (t:ℂ) • grad k (direction axes i) (X 2)

theorem Path.agrees (hc : 0 < c) (h : A.Minimal g f j) {i : Fin 3}
    (hi : i ≠ 2) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    A.restored t i = trajectory axes k c t X i := by
  rw [Path.restored,A.equal_field hc ((A.minimal_iff hc).mp h).2 i hi ht,
    trajectory,ite_eq_right hi]
  rfl

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
