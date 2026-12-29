import KSVacuum.CoverKernelSheets

/-!
# Finite boxes formed by repeating a cell in every direction
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets

variable {I : Type} {n m l r : ℕ}


abbrev Copies (I : Type) (r : ℕ) := I × Grid.Sites r r r

def residue (r : ℕ) (z : Sheet) : Grid.Sites r r r :=
  (z.1,z.2.1,z.2.2)

def box (I : Type) (r : ℕ) : Period (Lift I) (Copies I r) where
  project x := (x.1,residue r x.2)
  lift y := (y.1,y.2.1.valMinAbs,y.2.2.1.valMinAbs,y.2.2.2.valMinAbs)
  section_eq y := by simp [residue,ZMod.coe_valMinAbs]

theorem same_residue (z x y : Sheet) (e : residue r x = residue r y) :
    residue r (z+(y-x)) = residue r z := by
  have t : residue r (z+(y-x)) = residue r z + (residue r y - residue r x) := by
    simp [residue]
  rw [t,e,sub_self,add_zero]

theorem Invariant.copies {A : Lift I → Lift I → ℝ} (h : Invariant A) (r : ℕ) :
    (box I r).Joint A := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  obtain ⟨p,q⟩ := Prod.mk.inj e
  change i = j at p
  subst j
  refine ⟨Equiv.prodCongr (Equiv.refl I) (Equiv.addRight (y-x)),?_⟩
  rintro ⟨k,z⟩
  refine ⟨Prod.ext rfl (same_residue z x y q),?_⟩
  change A (i,y) (k,z+(y-x)) = _
  simpa only [show x+(y-x) = y by abel] using h i x k z (y-x)

theorem line_copies [NeZero n] (x : ZMod n) {u v : ℤ} (e : (v:ZMod r) = u)
    (h : u ≠ v) : r ≤ line.dist (coordinate x u) (coordinate x v) := by
  obtain ⟨k,t⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  have a : k ≠ 0 := by rintro b; rw [b,mul_zero] at t; omega
  change r ≤ (coordinate x u - coordinate x v).natAbs
  rw [show coordinate x u - coordinate x v = (n:ℤ) * (u-v) by unfold coordinate; ring,
    Int.natAbs_mul,Int.natAbs_natCast,t,Int.natAbs_mul,Int.natAbs_natCast]
  exact (Nat.le_mul_of_pos_right _ (by omega : 0 < k.natAbs)).trans
    (Nat.le_mul_of_pos_left _ (NeZero.pos n))

theorem box_separation [NeZero n] [NeZero m] [NeZero l] (p : I → Grid.Sites n m l) (r : ℕ) :
    (box I (r+1)).Separated (grid p) r := by
  rintro ⟨i,x,y,z⟩ ⟨j,u,v,w⟩ e ne
  obtain ⟨a,b⟩ := Prod.mk.inj e
  change j = i at a
  subst j
  obtain ⟨a,c⟩ := Prod.mk.inj b
  obtain ⟨d,f⟩ := Prod.mk.inj c
  rw [Grid.d,Nat.cast_le]
  refine (Nat.le_succ r).trans ?_
  change r+1 ≤ max (line.dist (coordinate (p i).1 x) (coordinate (p i).1 u))
    (max (line.dist (coordinate (p i).2.1 y) (coordinate (p i).2.1 v))
      (line.dist (coordinate (p i).2.2 z) (coordinate (p i).2.2 w)))
  by_cases ax : x = u
  · by_cases by' : y = v
    · have cw : z ≠ w := by rintro rfl; exact ne (by rw [ax,by'])
      exact le_max_of_le_right (le_max_of_le_right (line_copies _ f cw))
    exact le_max_of_le_right (le_max_of_le_left (line_copies _ d by'))
  exact le_max_of_le_left (line_copies _ a ax)

end Sheets

end KSVacuum.Hessian.Cover
