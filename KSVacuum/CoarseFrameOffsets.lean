import KSVacuum.CoarseFrameBins
import KSVacuum.RectHessianDistance
import KSVacuum.VarianceSymmetryProjection

/-!
# Unique lifts of neighboring sites in boxes smaller than half the period
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open TreeChart
variable {N M T D : ℕ} {x y : Vert N M T} {z w : Offset}

theorem arrive_eq (x : Vert N M T) (z : Offset) :
    arrive x z = (x.1 + z 0,x.2.1 + z 1,x.2.2 + z 2) := by
  rw [arrive,offsetAt,move_t,move_y,move_x]

theorem arrive_diff (x : Vert N M T) (z w : Offset)
    (u : ∀ i, (z i - w i).natAbs ≤ D) :
    Near D (arrive x w) (arrive x z) := by
  rw [arrive_eq,arrive_eq]
  exact ⟨⟨_,u 0,by simp [add_assoc]⟩,⟨_,u 1,by simp [add_assoc]⟩,⟨_,u 2,by simp [add_assoc]⟩⟩

theorem unique_lift (a : 2*D < N) (b : 2*D < M) (c : 2*D < T)
    (u : InBox z D) (v : InBox w D) (g : arrive x z = arrive x w) : z = w := by
  have aux (A : Offset) (f : InBox A D) (i : Fin 3) :
      0 - (D:ℤ) ≤ A i ∧ A i ≤ 0 + D := by have := f i; omega
  simp only [arrive_eq,Prod.mk.injEq,add_right_inj] at g
  funext i
  fin_cases i
  · exact Mesh.cast_box a (aux _ u 0) (aux _ v 0) g.1
  · exact Mesh.cast_box b (aux _ u 1) (aux _ v 1) g.2.1
  exact Mesh.cast_box c (aux _ u 2) (aux _ v 2) g.2.2

variable [NeZero N] [NeZero M] [NeZero T]

def offset (x y : Vert N M T) : Offset :=
  ![(y.1 - x.1).valMinAbs,(y.2.1 - x.2.1).valMinAbs,(y.2.2 - x.2.2).valMinAbs]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem arrive_offset (x y : Vert N M T) : arrive x (offset x y) = y := by
  simp [arrive_eq,offset,ZMod.coe_valMinAbs]

theorem offset_in (b : Near D x y) : InBox (offset x y) D := by
  have t := (Mesh.torus_iff _ _).mpr b.symm
  change max ((y.1-x.1).valMinAbs.natAbs) (max (y.2.1-x.2.1).valMinAbs.natAbs
    (y.2.2-x.2.2).valMinAbs.natAbs) ≤ D at t
  rw [max_le_iff,max_le_iff] at t
  intro i
  fin_cases i
  · exact t.1
  · exact t.2.1
  exact t.2.2

end KSVacuum.Haar.Forest.Rect.CoarseFrame
