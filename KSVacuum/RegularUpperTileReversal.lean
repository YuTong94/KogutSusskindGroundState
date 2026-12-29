import KSVacuum.RegularUpperTileAngle

/-!
# Location of a plaquette after reversing one or both of its directions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

open Folding (face error error_flip error_reverse)

def retreat (v : Vert N M T) (i : Fin 3) (r : Bool) := if r then v-step i else v

def advance (v : Place) (i : Fin 3) (r : Bool) := if r then v+step i else v

variable (U : Edge N M T → GroupQ) (i j : Fin 3)

theorem first_sign (v : Vert N M T) (r : Bool) (t : ℤ) :
    error U v i j (signed r 1) t = error U (retreat v i r) i j 1 t := by
  cases r
  · rfl
  change error U v i j (-1) t = error U (v-step i) i j 1 t
  rw [error_reverse,shift_neg_one]

theorem both_signs (v : Vert N M T) (r s : Bool) :
    error U v i j (signed r 1) (signed s 1) =
      face U (retreat (retreat v i r) j s) i j := by
  rw [first_sign,error_flip,first_sign,error_flip]
  simp only [error,walk_one,shift_one,face]

namespace View
variable (R : View N M T) (v : Place)

theorem point_advance :
    R.point (advance v i (R.facing i)) = retreat (R.point v) i (R.facing i) := by
  cases e : R.facing i
  · rfl
  change R.point (v+step i) = R.point v - step i
  rw [R.successor,e]
  exact shift_neg_one ..

def source := advance (advance v i (R.facing i)) j (R.facing j)

theorem angle_lift :
    angle (R.lift U) v i j = angle U (R.point (R.source i j v)) i j := by
  apply angle_congr
  rw [source,R.point_advance,R.point_advance,← both_signs]
  simp only [face,lift,error,R.successor]

end View

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
