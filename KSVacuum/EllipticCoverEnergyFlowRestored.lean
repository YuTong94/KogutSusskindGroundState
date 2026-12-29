import KSVacuum.EllipticCoverEnergyFlowMinimal

/-!
# Circulations of minimizing paths after restoring the constant temporal density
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
open PeriodicGrid.Forms

def Path.edge (G H : AxisMap r) (t : ℝ) (i : Fin 3) (τ : ℤ) : PlaneC :=
  fun x y => reading G H (decide (i=0)) (decide (i=1)) x y τ (A.restored t i)

def Path.space (G H : AxisMap r) (t : ℝ) (x y τ : ℤ) :=
  turn x y (A.edge G H t 0 τ) (A.edge G H t 1 τ)

def Path.time (G H : AxisMap r) (R t : ℝ) (i : Fin 3) (x y τ : ℤ) :=
  A.edge G H (t+R) i τ x y - A.edge G H t i τ x y - jump i x y (upright G H X τ)

theorem Path.edge_eq (hc : 0 < c) (h : A.Minimal g f j) {i : Fin 3}
    (hi : i ≠ 2) (ht : t ∈ Set.Icc (0:ℝ) 1) (τ : ℤ) :
    A.edge G H t i τ = side G H k c t X i τ := by
  unfold Path.edge side
  rw [A.agrees hc h hi ht]

theorem Path.space_eq (hc : 0 < c) (h : A.Minimal g f j)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (x y τ : ℤ) :
    A.space G H t x y τ = spatialAngle G H k c t X x y τ := by
  unfold Path.space spatialAngle
  rw [A.edge_eq hc h (i := 0) (by decide) ht,A.edge_eq hc h (i := 1) (by decide) ht]

theorem Path.time_eq (hc : 0 < c) (h : A.Minimal g f j) (s : Level k r R)
    {i : Fin 3} (hi : i ≠ 2) (ht : 0 ≤ t) (he : t+R ≤ 1) (x y τ : ℤ) :
    A.time G H R t i x y τ = temporalAngle G H k c R t X i x y τ := by
  have hr := s.radius
  unfold Path.time temporalAngle
  rw [A.edge_eq hc h hi (show t+R ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,he⟩),
    A.edge_eq hc h hi (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht,by linarith⟩)]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
