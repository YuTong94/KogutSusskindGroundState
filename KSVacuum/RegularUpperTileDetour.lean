import KSVacuum.RegularUpperTileView

/-!
# Transporting signed detours through an oriented coordinate view
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

namespace View
variable (R : View N M T) (U : Edge N M T → GroupQ)
  (v : Place) (i : Fin 3) (x y d : ℤ)

theorem walk_forward (n : ℕ) :
    walk (R.lift U) v i n = walk U (R.point v) i (signed (R.facing i) n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walk_nat,segment_tail,← walk_nat,ih]
    change _ * walk U (R.point (shiftAt v i n)) i (signed (R.facing i) 1) = _
    rw [R.moves,walk_join,Nat.cast_succ,signed_sum]

theorem walk_lift :
    walk (R.lift U) v i d = walk U (R.point v) i (signed (R.facing i) d) := by
  rcases le_total 0 d with w|w
  · have f : d = (d.toNat:ℤ) := by omega
    rw [f,R.walk_forward]
  have f : d = -((-d).toNat:ℤ) := by omega
  rw [f,walk_negative,← walk_nat,R.walk_forward,R.moves,signed_neg,← walk_back]
  rw [shift_sum,neg_add_cancel,shift_zero]

theorem connects :
    connector (R.lift U) v x y =
      connector U (R.point v) (signed (R.facing 0) x) (signed (R.facing 1) y) := by
  rw [connector,connector,R.walk_lift,R.walk_lift,R.moves]

theorem detour_lift :
    detour (R.lift U) v i x y d = detour U (R.point v) i
      (signed (R.facing 0) x) (signed (R.facing 1) y) (signed (R.facing i) d) := by
  rw [detour,detour,R.connects,R.connects,R.walk_lift,offsetAt,offsetAt,
    R.moves,R.moves,R.moves]

end View

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
