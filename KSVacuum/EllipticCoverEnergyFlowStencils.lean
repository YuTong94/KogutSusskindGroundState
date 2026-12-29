import KSVacuum.EllipticCoverEnergyFlowGrowing
import KSVacuum.EllipticPeriodicPulses

/-!
# Local realization of an intermediate stencil by arbitrarily large periodic grids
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
variable {r : ℕ} {g f : AxisMap r} {U : Coeff} {B c α R t : ℝ}
  {i₀ : Fin 3} {x y τ u v : ℤ} {a b₀ : Bool}

def Matches (g g' : AxisMap r) (x : ℤ) :=
  g'.t x = g.t x ∧ ∀ e U, g'.sample e U x = g.sample e U x

def Local (g f : AxisMap r) (x y : ℤ) (N : ℕ) :=
  ∃ (g' f' : AxisMap r) (m : ℕ) (_ : NeZero m) (_ : NeZero N),
    g'.Repeats m N ∧ f'.Repeats m N ∧ ColumnMass g' m N ∧ ColumnMass f' m N ∧
      Matches g g' x ∧ Matches f f' y

def Testable (g f : AxisMap r) :=
  ∀ x y : ℤ, ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ᶠ d in atTop, Local g f x y (N d)

theorem testable_unit : Testable identityAxis identityAxis := by
  intro x y
  refine ⟨id,tendsto_id,?_⟩
  filter_upwards [eventually_ge_atTop 1] with d h
  let : NeZero d := ⟨by omega⟩
  exact ⟨_,_,d,inferInstance,this,(identity_regular d).toRepeats,(identity_regular d).toRepeats,
    identity_mass d,identity_mass d,⟨rfl,fun _ _ => rfl⟩,⟨rfl,fun _ _ => rfl⟩⟩

theorem testable_word (s u : Pattern n) (hb : 0 < b) : Testable (s.axis hb) (u.axis hb) := by
  let : NeZero b := ⟨hb.ne'⟩
  intro x y
  refine ⟨fineCount n b,tendsto_atTop_mono (f := id) (fun d => ?_) tendsto_id,?_⟩
  · have e : d+1 ≤ 2*b*(d+1) := Nat.le_mul_of_pos_left _ (by positivity)
    change d ≤ fineCount n b d
    unfold fineCount
    omega
  filter_upwards [eventual_window s hb {x},eventual_window u hb {y}] with d h p
  obtain ⟨hx,_,hs⟩ := h x (mem_singleton_self _)
  obtain ⟨hy,_,hu⟩ := p y (mem_singleton_self _)
  exact ⟨_,_,width d,inferInstance,inferInstance,(regular s hb d).toRepeats,
    (regular u hb d).toRepeats,Exhaustion.mass s hb d,Exhaustion.mass u hb d,⟨hx,hs⟩,⟨hy,hu⟩⟩

theorem Matches.read {g' f' : AxisMap r} (h : Matches g g' x) (p : Matches f f' y)
    (a b : Bool) (V : PlaneC) : readC g' f' a b V x y = readC g f a b V x y := by
  simp only [readC,readR,h.2,p.2]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
