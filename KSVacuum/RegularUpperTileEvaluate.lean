import KSVacuum.RegularUpperTileKnots
import KSVacuum.RegularUpperTileProgram
import KSVacuum.RegularUpperTileCompatible

/-!
# Evaluation of one local block against a physical mesh with the same three words
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

namespace Program

variable [NeZero n] [NeZero m] [NeZero l]

theorem step_physical {p : ℕ} (Q : Mesh p N M T n m l)
    (P : Zoom k A B C a b c) (hk : 0 < k) (D E : Coordinates) (e : p = k)
    (x : Knots P.east Q.east.axis.t D.east E.east)
    (y : Knots P.north Q.north.axis.t D.north E.north)
    (t : Knots P.time Q.time.axis.t D.time E.time)
    (U : Edge N M T → GroupQ) :
    Same a b c ((step P hk).run ((D.view N M T).lift U))
      ((E.view n m l).lift (Q.block U)) := by
  subst p
  have h : Match P (D.view N M T) (E.view n m l) Q :=
    aligned_match (P := P) (Q := Q) (D := D) (E := E)
      ⟨x.flip,x.eval⟩ ⟨y.flip,y.eval⟩ ⟨t.flip,t.eval⟩
  exact h.block U

end Program

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
