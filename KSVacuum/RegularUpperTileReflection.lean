import KSVacuum.RegularUpperTileMirror
import KSVacuum.RegularUpperTileFrame

/-!
# Plaquette failure is independent of the orientation of a coarse tile
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

namespace Coordinates

theorem reflected_pos (x z d : ℤ) (r : Bool) :
    (Axis.start x 7 r).pos (z + if r then d else 0) = x + mirrorCoord r z d := by
  cases r <;> simp [Axis.forward,Axis.backward,mirrorCoord]
  omega

variable (x y t : ℤ) (r s u : Bool) (v : Place) (i j : Fin 3)

theorem reflected_point :
    let R := (window 7 7 7 x y t r s u).view N M T
    R.point (R.source i j v) =
      ((front x y t).view N M T).point (mirror ![r,s,u] i j v) := by
  dsimp only
  rw [at_point,at_point,coord_source,coord_source,coord_source,
    coord_mirror,coord_mirror,coord_mirror]
  change ((↑((Axis.start x 7 r).pos (coord v 0 + if r then rise i j 0 else 0)) : ZMod N),
    (↑((Axis.start y 7 s).pos (coord v 1 + if s then rise i j 1 else 0)) : ZMod M),
    (↑((Axis.start t 7 u).pos (coord v 2 + if u then rise i j 2 else 0)) : ZMod T)) = _
  rw [reflected_pos,reflected_pos,reflected_pos]
  rfl

variable (U : Edge N M T → GroupQ)

theorem front_angle :
    angle (((front x y t).view N M T).lift U) v i j =
      angle U (((front x y t).view N M T).point v) i j := by
  rw [View.angle_lift]
  have a (p : Fin 3) : ((front x y t).view N M T).facing p = false := by
    fin_cases p <;> rfl
  simp [View.source,a,advance]

theorem reflected_angle :
    angle (((window 7 7 7 x y t r s u).view N M T).lift U) v i j =
      angle (((front x y t).view N M T).lift U) (mirror ![r,s,u] i j v) i j := by
  rw [front_angle,View.angle_lift]
  exact congrArg (fun p => angle U p i j) (reflected_point x y t r s u v i j)

theorem reflected_fails (θ : ℝ) :
    ((window 7 7 7 x y t r s u).view N M T).lift U ∈ fails θ ↔
      ((front x y t).view N M T).lift U ∈ fails θ := by
  constructor
  · rintro ⟨v,i,j,p,q⟩
    exact ⟨_,i,j,p.mirror ![r,s,u],q.trans_eq (reflected_angle ..)⟩
  rintro ⟨v,i,j,p,q⟩
  refine ⟨_,i,j,p.mirror ![r,s,u],?_⟩
  rw [reflected_angle,mirror_twice]
  exact q

end Coordinates

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
