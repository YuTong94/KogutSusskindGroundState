import KSVacuum.RectWordAvoid

/-!
# Only the unshifted lattice point of a short coordinate interval can be an anchor
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable [NeZero N] [NeZero n] (D : Partition k N n) (u : ZMod n) (a : ℤ)

theorem Partition.short_back (p : 0 < a) (q : a < k) :
    D.coord (D.base u + (a : ZMod N)) ≠ 0 := by
  have r : a.toNat < D.length u := by have := (D.limits u).1; omega
  have b := (D.decode u r).2
  rw [← Int.cast_natCast (R := ZMod N),Int.toNat_of_nonneg p.le] at b
  omega

theorem Partition.nearby (p : a ≠ 0) (q : a.natAbs < k) :
    D.coord (D.base u + (a : ZMod N)) ≠ 0 := by
  rcases p.lt_or_gt with h|h
  · intro c
    obtain ⟨w,l⟩ := (D.root_iff _).mp c
    have e := D.short_back w (-a) (by omega) (by omega)
    rw [← l,Int.cast_neg,add_neg_cancel_right] at e
    exact e (D.at_base u).2
  exact D.short_back u a h (by omega)

variable [NeZero m] [NeZero l] [NeZero M] [NeZero T]
variable (P : Mesh k N M T n m l) (v : Vert n m l) (i : Fin 3)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem move_x (x : Vert N M T) :
    shiftAt x 0 a = (x.1+(a:ZMod N),x.2.1,x.2.2) := by
  rcases x with ⟨x,y,z⟩
  simp [shiftAt,step,Prod.smul_mk,zsmul_eq_mul,Prod.mk_add_mk]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem move_y (x : Vert N M T) :
    shiftAt x 1 a = (x.1,x.2.1+(a:ZMod M),x.2.2) := by
  rcases x with ⟨x,y,z⟩
  simp [shiftAt,step,Prod.smul_mk,zsmul_eq_mul,Prod.mk_add_mk]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem move_t (x : Vert N M T) :
    shiftAt x 2 a = (x.1,x.2.1,x.2.2+(a:ZMod T)) := by
  rcases x with ⟨x,y,z⟩
  simp [shiftAt,step,Prod.smul_mk,zsmul_eq_mul,Prod.mk_add_mk]

theorem Mesh.short_move (p : a ≠ 0) (q : a.natAbs < k) :
    ¬P.rooted (shiftAt (P.anchor v) i a) := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [move_x]
    simp [rooted,anchor,P.east.nearby v.1 a p q]
  · rw [move_y]
    simp [rooted,anchor,P.north.nearby v.2.1 a p q]
  rw [move_t]
  simp [rooted,anchor,P.time.nearby v.2.2 a p q]

end KSVacuum.Haar.Forest.Rect
