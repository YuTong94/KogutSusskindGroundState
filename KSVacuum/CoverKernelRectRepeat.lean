import KSVacuum.CoverKernelRectExtend

/-!
# A periodic rectangular word with the prescribed two orientations
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace MicroSlice.Tile.Local.Cuts
variable {k A a m j x : ℕ} (P : Cuts k A a)

theorem mirrored_period (hx : 2 ∣ x) (t : ℤ) :
    P.mirrored (t + x*((a:ℤ)+1)) = P.mirrored t + x*((A:ℤ)+1) := by
  have b : Even (x:ℤ) := (Int.even_natCast x).mpr (even_iff_two_dvd.mpr hx)
  rw [mirrored,mirrored,Int.add_mul_ediv_right _ _ (by omega),
    Int.add_mul_emod_self_right,side,side]
  simp only [Int.even_add,b,iff_true]
  ring

def reflectedAxis (h : 100 ≤ k) (hx : 2 ∣ x) (e : a+1 = 8*m^j) :
    Partition k (x*(A+1)) (x*8*m^j) :=
  RectPlan.ofWord (P.reflectedWord h)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 2 ∣ 8) x) _) (by
      intro i
      change P.mirrored _ = P.mirrored i + _
      rw [mul_assoc x 8,← e,Nat.cast_mul,Nat.cast_mul,Nat.cast_succ,Nat.cast_succ]
      exact P.mirrored_period hx i)

theorem axis_closed (h : 100 ≤ k) (hx : 2 ∣ x) (e : a+1 = 8*m^j)
    (i : ZMod x) (t : ℤ) (lo : 0 ≤ t) (hi : t ≤ (a:ℤ)+1) :
    (P.reflectedAxis h hx e).axis.t (i.val*((a:ℤ)+1)+t) =
      i.val*((A:ℤ)+1) + if Even i.val then P.t t else (A:ℤ)+1-P.t (a+1-t) := by
  have w := P.mirrored_closed (↑i.val) t lo hi
  simp only [side,Int.even_natCast] at w
  exact w

end MicroSlice.Tile.Local.Cuts

end KSVacuum.Haar.Forest.Rect.Mesh
