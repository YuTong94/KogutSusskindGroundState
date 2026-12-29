import KSVacuum.CoverKernelRectRepeat
import KSVacuum.CoverKernelRectRun

/-!
# Actual grid runs obtained from two reflected tile words
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RectPlan

open MicroSlice.Tile.Local

variable {x y l m n j A B a b : ℕ} (P : Cuts n A a) (Q : Cuts n B b)
  (px : 0 < x) (py : 0 < y) (pl : 0 < l) (ex : 2 ∣ x) (ey : 2 ∣ y) (el : 2 ∣ l)
  (hm : 100 ≤ m) (lo : m ≤ n) (hi : n ≤ m^2) (dx : a+1 = 8*m^j) (dy : b+1 = 8*m^j)

/-- The reflected tile counts are x and y. Each tile has exactly eight
intervals on either terminal spatial axis. -/
def reflected : RectPlan (x*(A+1)) (y*(B+1)) (x*8) (y*8) l m n j where
  q_pos := Nat.mul_pos px (by decide)
  r_pos := Nat.mul_pos py (by decide)
  l_pos := pl
  east_even := dvd_mul_of_dvd_right (by decide : 2 ∣ 8) _
  north_even := dvd_mul_of_dvd_right (by decide : 2 ∣ 8) _
  temporal := el
  large := hm
  lower := lo
  upper := hi
  east := P.reflectedAxis (hm.trans lo) ex dx
  north := Q.reflectedAxis (hm.trans lo) ey dy
  east_ordinary := fun _ _ => rfl
  north_ordinary := fun _ _ => rfl

theorem reflected_east (i : ZMod x) (t : ℤ) (p : 0 ≤ t) (u : t ≤ (a:ℤ)+1) :
    (reflected P Q px py pl ex ey el hm lo hi dx dy).east.axis.t (i.val*((a:ℤ)+1)+t) =
      i.val*((A:ℤ)+1) + if Even i.val then P.t t else (A:ℤ)+1-P.t (a+1-t) :=
  P.axis_closed (hm.trans lo) ex dx i t p u

theorem reflected_north (i : ZMod y) (t : ℤ) (p : 0 ≤ t) (u : t ≤ (b:ℤ)+1) :
    (reflected P Q px py pl ex ey el hm lo hi dx dy).north.axis.t (i.val*((b:ℤ)+1)+t) =
      i.val*((B:ℤ)+1) + if Even i.val then Q.t t else (B:ℤ)+1-Q.t (b+1-t) :=
  Q.axis_closed (hm.trans lo) ey dy i t p u

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
