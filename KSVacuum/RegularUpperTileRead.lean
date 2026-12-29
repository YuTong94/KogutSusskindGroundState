import KSVacuum.RegularUpperTilePosition
import KSVacuum.RegularUpperTileFrame

/-!
# The closed array determines every interior link of its integer lift
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

theorem read_lift (a b c : ℕ) (x y t : ℤ) (r s u : Bool) (U : Edge N M T → GroupQ) :
    Same a b c (@fill a b c (orient r s u (read x y t U)))
      (((Coordinates.window a b c x y t r s u).view N M T).lift U) := by
  intro v i h _
  have p : 1 ≤ coord v 0 ∧ coord v 0 ≤ a := h 0
  have q : 1 ≤ coord v 1 ∧ coord v 1 ≤ b := h 1
  have g : 1 ≤ coord v 2 ∧ coord v 2 ≤ c := h 2
  rw [View.lift_apply,Coordinates.at_point]
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [outgoingX]
    simp only [fill,Matrix.cons_val_zero,orient_east,read,Coordinates.window,
      Coordinates.view,longitudinal r x p.1 p.2,transverse s y q.1 q.2,transverse u t g.1 g.2]
    rfl
  · rw [outgoingY]
    simp only [fill,Matrix.cons_val_one,orient_north,read,Coordinates.window,
      Coordinates.view,transverse r x p.1 p.2,longitudinal s y q.1 q.2,transverse u t g.1 g.2]
    rfl
  rw [outgoingT]
  simp only [fill,Matrix.cons_val_two,orient_time,read,Coordinates.window,
    Coordinates.view,transverse r x p.1 p.2,transverse s y q.1 q.2,longitudinal u t g.1 g.2]
  rfl

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
