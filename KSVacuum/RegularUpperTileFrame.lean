import KSVacuum.RegularUpperTileAxis

/-!
# A rectangular view specified by three independent integer-coordinate axes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

structure Coordinates where
  east : Axis
  north : Axis
  time : Axis

namespace Coordinates
variable (D : Coordinates)

def view (N M T : ℕ) : View N M T where
  origin := (D.east.origin,D.north.origin,D.time.origin)
  facing := ![D.east.flip,D.north.flip,D.time.flip]

theorem at_point (v : Place) :
    (D.view N M T).point v =
      (↑(D.east.pos (coord v 0)), ↑(D.north.pos (coord v 1)), ↑(D.time.pos (coord v 2))) := by
  simp [view,View.point,Axis.pos]

def window (a b c : ℕ) (x y t : ℤ) (r s u : Bool) : Coordinates :=
  ⟨Axis.start x a r,Axis.start y b s,Axis.start t c u⟩

def front (x y t : ℤ) : Coordinates :=
  ⟨⟨x,false⟩,⟨y,false⟩,⟨t,false⟩⟩

theorem window_front (x y t : ℤ) : window a b c x y t false false false = front x y t := rfl

end Coordinates

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
