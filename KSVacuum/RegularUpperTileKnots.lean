import KSVacuum.RegularUpperTileFrame
import KSVacuum.RegularUpperChessOrientation

/-!
# Alignment with straight steps and with reflected knot words
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

/-- A property of integer knots independent of the period and the pitch
stored in the physical mesh. -/
structure Knots (P : Cuts k A a) (f : ℤ → ℤ) (u v : Axis) : Prop where
  flip : v.flip = u.flip
  eval : ∀ i : ℤ, 0 ≤ i → i ≤ (a:ℤ)+1 → f (v.pos i) = u.pos (P.t i)

namespace Knots

variable {f : ℤ → ℤ}

theorem straight (p : A+1 = (a+1)*k) (e : ∀ x : ℤ, f x = x*k)
    (o : ℤ) (r : Bool) :
    Knots (Cuts.straight p) f (Axis.start (o*k) A r) (Axis.start o a r) := by
  refine ⟨rfl,fun i _ _ => ?_⟩
  rw [e]
  change _ = (Axis.start (o*k) A r).pos (i*k)
  cases r
  · rw [Axis.forward,Axis.forward,add_mul]
  have h : (A:ℤ)+1 = ((a:ℤ)+1)*k := by exact_mod_cast p
  rw [Axis.backward,Axis.backward,h,sub_mul,add_mul]

theorem direct (P : Cuts k A a) (o : ℤ) (e : ∀ i, P.t i = f (o+i) - f o) :
    Knots P f (Axis.start (f o) A false) (Axis.start o a false) := by
  refine ⟨rfl,fun i _ _ => ?_⟩
  rw [Axis.forward,Axis.forward,e]
  omega

theorem reflected (P : Cuts k A a) (o O : ℤ) (r : Bool)
    (e : ∀ i : ℤ, 0 ≤ i → i ≤ (a:ℤ)+1 → f (o+i) =
      O + if r then (A:ℤ)+1-P.t (a+1-i) else P.t i) :
    Knots P f (Axis.start O A r) (Axis.start o a r) := by
  refine ⟨rfl,fun i p q => ?_⟩
  cases r
  · rw [Axis.forward,Axis.forward]
    exact e i p q
  rw [Axis.backward,Axis.backward,add_sub_assoc,e _ (by omega) (by omega),
    ite_eq_left rfl,sub_sub_cancel]
  omega

theorem alternate (P : Cuts k A a) (i : ZMod (2*m))
    (e : ∀ z : ℤ, 0 ≤ z → z ≤ (a:ℤ)+1 →
      f (i.val*((a:ℤ)+1)+z) =
        i.val*((A:ℤ)+1) + if Even i.val then P.t z else (A:ℤ)+1-P.t (a+1-z)) :
    Knots P f (Axis.start (i.val*((A:ℤ)+1)) A (sign i))
      (Axis.start (i.val*((a:ℤ)+1)) a (sign i)) := by
  apply reflected
  intro z p q
  rw [e z p q,sign]
  split <;> rfl

end Knots

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
