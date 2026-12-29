import KSVacuum.RegularUpperTileInterior

/-!
# Coordinate views on a torus allowing independent axis reversals
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def signed (r : Bool) (d : ℤ) := if r then -d else d

@[simp] theorem signed_zero (r : Bool) : signed r 0 = 0 := by
  cases r <;> simp [signed]

theorem signed_sum (r : Bool) (a b : ℤ) : signed r (a+b) = signed r a + signed r b := by
  cases r
  · rfl
  change -(a+b) = -a + -b
  omega

theorem signed_neg (r : Bool) (a : ℤ) : signed r (-a) = -signed r a := by
  cases r <;> rfl

structure View (N M T : ℕ) where
  origin : Vert N M T
  facing : Fin 3 → Bool

namespace View
variable (R : View N M T) (v : Place) (i : Fin 3)

def point : Vert N M T :=
  (R.origin.1 + ↑(signed (R.facing 0) (coord v 0)),
   R.origin.2.1 + ↑(signed (R.facing 1) (coord v 1)),
   R.origin.2.2 + ↑(signed (R.facing 2) (coord v 2)))

theorem moves (d : ℤ) :
    R.point (shiftAt v i d) = shiftAt (R.point v) i (signed (R.facing i) d) := by
  simp only [point,coord_shift]
  fin_cases i <;> simp [signed_sum,move_x,move_y,move_t,add_assoc]

theorem successor : R.point (v+step i) =
    shiftAt (R.point v) i (signed (R.facing i) 1) := by
  rw [← shift_one,R.moves]

def lift (U : Edge N M T → GroupQ) : Field :=
  fun e => walk U (R.point e.1) e.2 (signed (R.facing e.2) 1)

theorem lift_apply (U : Edge N M T → GroupQ) :
    R.lift U (v,i) = outgoingValue U (R.point v) (i,R.facing i) := by
  change walk U (R.point v) i (signed (R.facing i) 1) = _
  cases R.facing i
  · exact walk_one ..
  exact walk_minus ..

end View

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
