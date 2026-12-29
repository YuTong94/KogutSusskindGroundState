import KSVacuum.EllipticCoverEnergyFlowStationary

/-!
# Exact minima for arbitrary finitely supported cover data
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
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (D : Responses g f c) (v : Energy.Lattice)
variable (J : Finset Index) (F : Coeff)

def Responses.lift := ∑ j ∈ J, F j • D.field j

def trunc (J : Finset Index) (F : Coeff) : Coeff := fun i => if i ∈ J then F i else 0

theorem Responses.read : coarse g f (D.lift J F) = trunc J F := by
  rw [Responses.lift,map_sum]
  have a (i : Index) : coarse g f (D.field i) = impulse i := (D.minimum i).1
  simp_rw [map_smul,a]
  funext i
  simp [Finset.sum_apply,impulse,trunc]

include z hc in
theorem Responses.stationary : Stationary g f c (D.lift J F) := by
  intro Y v
  rw [Responses.lift,map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul,(D.minimum i).stationary z hc _ v,smul_zero]

def Achieves (g f : AxisMap k) (c : ℝ) (F : Coeff) (X : Fields₂) :=
  coarse g f X = F ∧ ∀ Y, coarse g f Y = F → action axes k c X ≤ action axes k c Y

include z hc in
theorem Responses.achieves : Achieves g f c (trunc J F) (D.lift J F) :=
  ⟨D.read J F,fun _ h =>
    ((D.stationary z hc J F).result hc (h.trans (D.read J F).symm)).1⟩

include z hc in
theorem Responses.agrees (h : Achieves g f c (trunc J F) Y) :
    EqualFaces axes k Y (D.lift J F) :=
  ((D.stationary z hc J F).result hc (h.1.trans (D.read J F).symm)).2 (h.2 _ (D.read J F))

include z hc in
theorem Responses.inside_eq (h : Achieves g f c (trunc J F) Y) (t : ℝ) :
    inside axes k c t Y = inside axes k c t (D.lift J F) :=
  same_inside _ _ (D.agrees z hc J F h)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
