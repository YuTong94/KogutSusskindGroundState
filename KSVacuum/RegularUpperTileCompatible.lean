import KSVacuum.RegularUpperTileFrame
import KSVacuum.RegularUpperTileMatch

/-!
# Alignment of three independent knot words implies equality of the oriented blocks
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {P : Zoom k A B C a b c} {Q : Mesh k N M T n m l} {D E : Coordinates}
  [NeZero n] [NeZero m] [NeZero l]
  (x : Aligned P.east Q.east D.east E.east)
  (y : Aligned P.north Q.north D.north E.north)
  (t : Aligned P.time Q.time D.time E.time)
include x y t

theorem aligned_match : Match P (D.view N M T) (E.view n m l) Q := by
  constructor
  · simp only [Coordinates.view,x.facing,y.facing,t.facing]
  · intro v h
    obtain ⟨p,q,r⟩ := (inside_iff _).mp h
    rw [D.at_point,E.at_point,Mesh.anchor]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (x.base (i := decode v.1) (by omega) (by omega)).symm
    · exact (y.base (i := decode v.2.1) (by omega) (by omega)).symm
    exact (t.base (i := decode v.2.2) (by omega) (by omega)).symm
  intro v i h _
  obtain ⟨p,q,r⟩ := (inside_iff _).mp h
  rw [E.at_point]
  fin_cases i
  · exact x.travel (i := decode v.1) (by omega) p.2
  · exact y.travel (i := decode v.2.1) (by omega) q.2
  exact t.travel (i := decode v.2.2) (by omega) r.2

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
