import KSVacuum.EllipticCoverEnergyFlowShift
import KSVacuum.EllipticPeriodicRebase

/-!
# The full family of translated cover constraints and their centered forms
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

def CompleteGrid (g f : AxisMap k) (c B α : ℝ) :=
  ∀ (x y : ℤ) (a : Fin 3), ∃ g' f' : AxisMap k, Based g g' x ∧ Based f f' y ∧
    Exhaustion.Columns g' f' ∧ Nonempty (Response g' f' c B α a)

theorem unit_columns : Exhaustion.Columns identityAxis identityAxis := by
  intro a z
  have h : (fun p => ‖entry identityAxis identityAxis a z p‖) = fun p =>
      if p = z then (1:ℝ) else 0 := by
    funext p
    rw [entry_id]
    split <;> simp
  rw [h]
  exact ⟨(hasSum_ite_eq z 1).summable,(hasSum_ite_eq z 1).tsum_eq.le⟩

theorem complete_unit (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α) (z : 2*α ≤ jointExponent B) :
    CompleteGrid identityAxis identityAxis c B α :=
  fun x y a => ⟨_,_,identity_based x,identity_based y,unit_columns,single_response hc e w z a⟩

theorem complete_word (s p : Pattern n) (hb : 0 < b) (hc : 0 < c) (e : scale c ≤ B)
    (w : Rate B α) (z : 2*α ≤ jointExponent B) : CompleteGrid (s.axis hb) (p.axis hb) c B α := by
  let : NeZero b := ⟨hb.ne'⟩
  exact fun x y a => ⟨_,_,pattern_based s hb x,pattern_based p hb y,columns _ _ hb,
    patterned_response s p hb hc e w z a (b*x) (b*y)⟩

def impulse (j : Index) : Coeff := fun z => if z = j then 1 else 0

def Pulse (g f : AxisMap k) (c : ℝ) (j : Index) (X : VectorField Energy.Lattice 2) :=
  read g f (flat X) = impulse j ∧
    ∀ Y, read g f (flat Y) = impulse j → action axes k c X ≤ action axes k c Y

def shiftByRoot (g f : AxisMap k) (j : Index) : Energy.Lattice :=
  (j.1,g.t j.2.2.1,f.t j.2.2.2)

theorem recenter (w : Based g g' x) (p : Based f f' y) (X : VectorField Energy.Lattice 2)
    (τ : ℤ) (z : Index) :
    read g' f' (flat (reposition (τ,g.t x,f.t y) X)) z =
      read g f (flat X) (Energy.offset (τ,x,y) z) := by
  obtain ⟨t,i,u,v⟩ := z
  let D := planeAt (flat X) (t+τ) i
  change Exhaustion.spatial g' f' i (fun s r => D (s+g.t x) (r+f.t y)) u v =
    Exhaustion.spatial g f i D (u+x) (v+y)
  rw [Exhaustion.spatial,Exhaustion.spatial,readC,readC,w.plane p (fun z t => (D z t).re),
    w.plane p (fun z t => (D z t).im)]

theorem center_iff (w : Based g g' x) (p : Based f f' y) :
    read g' f' (flat (reposition (τ,g.t x,f.t y) X)) = unitAt a ↔
      read g f (flat X) = impulse (τ,a,x,y) := by
  have q (z : Index) : impulse (τ,a,x,y) (Energy.offset (τ,x,y) z) = unitAt a z := by
    rcases z with ⟨t,i,u,v⟩
    simp [impulse,Energy.offset,unitAt]
  constructor
  · intro e
    funext z
    have b := congrFun e (Energy.offset (-(τ,x,y)) z)
    rw [recenter w p,← q] at b
    simpa only [Energy.offset,Prod.fst_neg,Prod.snd_neg,neg_add_cancel_right,Prod.mk.eta] using b
  intro e
  funext z
  rw [recenter w p,e,q]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
