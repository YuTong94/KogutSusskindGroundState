import KSVacuum.RectForestCoordinates

/-!
# Single-step moves of half-open coordinates in either direction
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open Uneven Uneven.Slab Uneven.Slab.Elliptic
variable {k n m l r N M T : ℕ} [NeZero n] [NeZero m] [NeZero l]
  [NeZero N] [NeZero M] [NeZero T]
variable (a : Partition k N n) (x : ZMod N) (i : ZMod n)

namespace Partition

theorem back (h : a.coord x ≠ 0) :
    a.owner (x-1) = a.owner x ∧ a.coord (x-1) + 1 = a.coord x := by
  have b := a.below x
  have q := a.decode (a.owner x) (r := a.coord x - 1) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one,← add_sub_assoc,reconstruct] at q
  exact ⟨q.1,by omega⟩

theorem forward (h : a.coord x + 1 < a.length (a.owner x)) :
    a.owner (x+1) = a.owner x ∧ a.coord (x+1) = a.coord x + 1 := by
  have q := a.decode _ h
  rw [Nat.cast_add,Nat.cast_one,← add_assoc,reconstruct] at q
  exact q

theorem across (h : ¬a.coord x + 1 < a.length (a.owner x)) :
    a.owner (x+1) = a.owner x + 1 ∧ a.coord (x+1) = 0 := by
  have b := a.below x
  have q := a.at_base (a.owner x+1)
  rw [← cross,show a.length (a.owner x) = a.coord x + 1 by omega,Nat.cast_add,Nat.cast_one,
    ← add_assoc,reconstruct] at q
  exact q

theorem one_step : a.coord (a.base i + 1) = 1 := by
  have q := a.decode i (r := 1) (by have := (a.limits i).1; have := a.large; omega)
  simpa using q.2

theorem not_adjacent (h : a.coord x = 0) : a.coord (x+1) ≠ 0 := by
  obtain ⟨j,rfl⟩ := (a.root_iff x).mp h
  rw [one_step]
  decide

end Partition

end KSVacuum.Haar.Forest.Rect
