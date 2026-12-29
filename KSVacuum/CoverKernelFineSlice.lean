import KSVacuum.RectForestBonds
import KSVacuum.RectWordBlock

/-!
# Horizontal slices and signed transport at a retained time
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open scoped Quaternion
variable {k N T n l : ℕ} (U : Edge N N T → GroupQ) (v : Site) (t : ℤ) (i : Axis)

def point (N T : ℕ) (v : Site) (t : ℤ) : Vert N N T := (v.1,v.2,t)

def axis (i : Axis) : Fin 3 := directions.symm (some i)

def read (U : Edge N N T → GroupQ) (t : ℤ) : Links :=
  fun v i => reprQ (U (point N T v t,axis i))

theorem point_shift (d : ℤ) :
    shiftAt (point N T v t) (axis i) d = point N T (move v i d) t := by
  cases i
  · change shiftAt _ 0 _ = _
    simp [move_x,move,point]
  change shiftAt _ 1 _ = _
  simp [move_y,move,point]

theorem segment_read (r : ℕ) :
    reprQ (Rect.segment U (point N T v t) (axis i) r) =
      KSVacuum.segment (read U t) v i r := by
  induction r with
  | zero => exact map_one reprQ
  | succ r ih =>
    rw [segment_tail,map_mul,ih,point_shift,KSVacuum.segment]
    rfl

theorem walk_read (d : ℤ) :
    reprQ (walk U (point N T v t) (axis i) d) = line (read U t) v i d := by
  rw [line]
  split
  · rename_i h
    rw [← segment_read,← walk_nat,Int.toNat_of_nonneg h]
  rename_i h
  have e := walk_negative U (point N T v t) (axis i) (-d).toNat
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -d),neg_neg] at e
  rw [e,inv_repr,point_shift,segment_read]

theorem offset_point (a b : ℤ) :
    offsetAt (point N T v t) a b = point N T (v+(a,b)) t := by
  simp [offsetAt,move_x,move_y,point]

theorem connector_read (a b : ℤ) :
    reprQ (Rect.connector U (point N T v t) a b) =
      KSVacuum.connector (read U t) v (a,b) := by
  change reprQ (walk U (point N T v t) (axis .x) a *
    walk U (shiftAt (point N T v t) (axis .x) a) (axis .y) b) = _
  rw [map_mul,walk_read,point_shift,walk_read]
  rfl

theorem detour_read (a b d : ℤ) :
    reprQ (Rect.detour U (point N T v t) (axis i) a b d) =
      KSVacuum.detour (read U t) v i d (a,b) := by
  rw [Rect.detour,map_mul,map_mul,inv_repr,point_shift,offset_point,
    connector_read,connector_read,walk_read]
  rfl

end KSVacuum.Haar.Forest.Rect.Slices
