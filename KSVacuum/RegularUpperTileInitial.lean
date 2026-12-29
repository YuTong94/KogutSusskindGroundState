import KSVacuum.RegularUpperTileRun

/-!
# The entire observable with a nonconstant first mesh computed inside its own tile
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X Y d i j b : ℕ} [NeZero X] [NeZero Y] {ζ D β : ℝ}
  {t : GridRun X Y ζ D β d}

namespace Program

variable (hm : 0 < m) (hk : 0 < k) (P : Zoom k A B C (wide m j) (wide m j) (wide m j))

theorem initial_physical (h : j+1 ≤ d) (e : (t.move 0 (by omega)).k = k)
    (later : Straight t m 1 (j+1))
    (R : Coordinates) (x y z : ℤ) (r s u : Bool)
    (ex : Knots P.east (t.move 0 (by omega)).P.east.axis.t R.east (scaled m j x y z r s u).east)
    (ey : Knots P.north (t.move 0 (by omega)).P.north.axis.t R.north (scaled m j x y z r s u).north)
    (Z : Knots P.time (t.move 0 (by omega)).P.time.axis.t R.time (scaled m j x y z r s u).time)
    (U : (t.level 0).Links) :
    Same 7 7 7 ((initial hm hk P).run
      ((R.view (t.level 0).N (t.level 0).M (t.level 0).T).lift U))
      (((Coordinates.window 7 7 7 x y z r s u).view (t.level (j+1)).N (t.level (j+1)).M
        (t.level (j+1)).T).lift (t.historyField (j+1) h U)) := by
  have first := step_physical (t.move 0 (by omega)).P P hk R (scaled m j x y z r s u)
    e ex ey Z U
  exact ((uniform hm j).congr first).trans
    (uniform_physical hm (by omega : 1 ≤ d) h (by omega : 1+j = j+1) later x y z r s u U)

end Program

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
