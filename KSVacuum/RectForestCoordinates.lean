import KSVacuum.RectForestAxis

/-!
# The half-open coordinate decomposition, including the cyclic seam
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

omit [NeZero N] [NeZero n] in
theorem limits : k ≤ a.length i ∧ a.length i ≤ k+1 := by
  have q := (a.axis.span i.val).1
  have w := a.short i.val
  unfold length
  omega

omit [NeZero N] in
theorem below : a.coord x < a.length (a.owner x) := by
  have q := a.axis.cell_spec x.val
  change ((x.val:ℤ) - a.axis.t (a.axis.cell x.val)).toNat <
    a.length ((a.axis.cell x.val:ℤ):ZMod n)
  rw [length_cast]
  omega

theorem reconstruct : a.base (a.owner x) + (a.coord x:ZMod N) = x := by
  have h := (a.axis.cell_spec x.val).1
  change a.base ((a.axis.cell x.val:ℤ):ZMod n) + _ = _
  rw [base_cast,coord,← Int.cast_natCast (R := ZMod N),Int.toNat_of_nonneg (by omega),Int.cast_sub,
    Int.cast_natCast,ZMod.natCast_zmod_val,add_sub_cancel]

theorem decode {r : ℕ} (u : r < a.length i) :
    a.owner (a.base i + (r:ZMod N)) = i ∧ a.coord (a.base i + (r:ZMod N)) = r := by
  have h : a.axis.t i.val + r < a.axis.t ((i.val:ℤ)+1) := by unfold length at u; omega
  have q := a.axis.cell_eq (le_add_of_nonneg_right (by positivity : 0 ≤ (r:ℤ))) h
  unfold base knot
  rw [← Int.cast_natCast (R := ZMod N),← Int.cast_add,owner_cast,coord_cast,q,Int.cast_natCast,
    ZMod.natCast_zmod_val,add_sub_cancel_left,Int.toNat_natCast]
  exact ⟨rfl,rfl⟩

theorem at_base : a.owner (a.base i) = i ∧ a.coord (a.base i) = 0 := by
  simpa using a.decode i (r := 0) (by have := (a.limits i).1; have := a.large; omega)

theorem root_iff : a.coord x = 0 ↔ ∃ i, x = a.base i := by
  constructor
  · intro h
    exact ⟨a.owner x,by simpa [h] using (a.reconstruct x).symm⟩
  rintro ⟨i,rfl⟩
  exact (a.at_base i).2

omit [NeZero N] in
theorem cross : a.base i + (a.length i : ZMod N) = a.base (i+1) := by
  have h := (a.axis.span i.val).1
  have p : a.base (i+1) = (a.axis.t (i.val+1) : ZMod N) := by
    simpa using a.base_cast ((i.val:ℤ)+1)
  rw [p,length,← Int.cast_natCast (R := ZMod N),Int.toNat_of_nonneg (by omega),Int.cast_sub]
  exact add_sub_cancel _ _

end Partition

end KSVacuum.Haar.Forest.Rect
