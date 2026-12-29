import KSVacuum.RegularUpperTileView
import KSVacuum.RegularUpperTileCuts

/-!
# Oriented integer knots and signed travel along one axis
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

structure Axis where
  origin : ℤ
  flip : Bool

namespace Axis
variable (u : Axis)

def pos (i : ℤ) := u.origin + signed u.flip i

def start (x : ℤ) (w : ℕ) (b : Bool) : Axis :=
  ⟨if b then x + (w+1) else x,b⟩

theorem forward (x i : ℤ) (w : ℕ) : (start x w false).pos i = x+i := rfl

theorem backward (x i : ℤ) (w : ℕ) : (start x w true).pos i = x + (w+1) - i := rfl

theorem next (i : ℤ) : u.pos (i+1) = u.pos i + signed u.flip 1 := by
  rw [pos,pos,signed_sum,add_assoc]

theorem difference (i j : ℤ) :
    u.pos j - u.pos i = signed u.flip (j-i) := by
  rw [pos,pos,add_sub_add_left_eq_sub,sub_eq_add_neg j,signed_sum,signed_neg,sub_eq_add_neg]

end Axis

structure Aligned (P : Cuts k A a) (Q : Partition k N n) (u v : Axis) : Prop where
  facing : v.flip = u.flip
  knots : ∀ i, 0 ≤ i → i ≤ (a:ℤ)+1 → Q.axis.t (v.pos i) = u.pos (P.t i)

namespace Aligned
variable {P : Cuts k A a} {Q : Partition k N n} {u v : Axis}
  (h : Aligned P Q u v) {i : ℤ}
include h

theorem length (p : 0 ≤ i) (q : i ≤ a) :
    signed u.flip (P.t (i+1)-P.t i) =
      Q.axis.t (v.pos (i+1)) - Q.axis.t (v.pos i) := by
  rw [h.knots _ (by omega) (by omega),h.knots _ p (by omega),Axis.difference]

variable [NeZero n]

theorem base (p : 0 ≤ i) (q : i ≤ (a:ℤ)+1) :
    Q.base (v.pos i) = ↑(u.pos (P.t i)) := by rw [Q.base_cast,h.knots _ p q]

theorem travel (p : 0 ≤ i) (q : i ≤ a) :
    signed u.flip (P.t (i+1)-P.t i) =
      if u.flip then -(Q.length ((v.pos i:ZMod n)-1):ℤ) else (Q.length (v.pos i):ℤ) := by
  rw [h.length p q,v.next,h.facing]
  cases u.flip
  · rw [Q.length_cast,Int.toNat_of_nonneg]
    · rfl
    have := (Q.axis.span (v.pos i)).1
    omega
  rw [← Int.cast_one (R := ZMod n),← Int.cast_sub,Q.length_cast,Int.toNat_of_nonneg]
  · change Q.axis.t (v.pos i - 1) - Q.axis.t (v.pos i) = _
    rw [sub_add_cancel,neg_sub,ite_eq_left rfl]
  have := (Q.axis.span (v.pos i - 1)).1
  omega

end Aligned

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
