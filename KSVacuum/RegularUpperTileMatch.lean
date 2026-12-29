import KSVacuum.RegularUpperTileDetour
import KSVacuum.RegularUpperTileBlock
import KSVacuum.RegularUpperTileOffsets
import KSVacuum.RectWordEquivariance

/-!
# Signed compatibility of a local refinement with the physical quaternion block
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

/-- The child and parent views follow the same choices of coordinate
signs. The local knot values and lengths are tested only inside the tile. -/
structure Match (P : Zoom k A B C a b c) (R : View N M T) (S : View n m l)
    (Q : Mesh k N M T n m l) : Prop where
  faces : S.facing = R.facing
  anchor : ∀ v, Inside a b c v → R.point (P.anchor v) = Q.anchor (S.point v)
  length : ∀ v i, Inside a b c v → Inside a b c (v+step i) →
    signed (R.facing i) (P.width v i) = Q.travel (S.point v) (i,R.facing i)

namespace Match
variable {P : Zoom k A B C a b c} {R : View N M T} {S : View n m l}
  {Q : Mesh k N M T n m l} (h : Match P R S Q) (U : Edge N M T → GroupQ)
  {v : Place} {i : Fin 3} (p : Inside a b c v) (q : Inside a b c (v+step i))

include h p q in
theorem word (x y : ℤ) :
    P.word (R.lift U) v i x y = Q.word U (signed (R.facing 0) x) (signed (R.facing 1) y)
      (S.point v) (i,R.facing i) := by
  rw [Zoom.word,R.detour_lift,h.anchor v p,h.length v i p q]
  rfl

include h p q in
theorem raw :
    P.raw (R.lift U) v i = Q.raw U (S.point v) (i,R.facing i) := by
  unfold Zoom.raw
  simp_rw [h.word U p q]
  exact avg_signed (k := k) _ _ (fun x y => reprQ (Q.word U x y (S.point v) (i,R.facing i)))

variable [NeZero n] [NeZero m] [NeZero l]
include h in
theorem block : Same a b c (P.block (R.lift U)) (S.lift (Q.block U)) := by
  intro v i a b
  rw [S.lift_apply,h.faces,Q.outgoing_block]
  refine congrArg₂ normalize (h.raw U a b) ?_
  simpa only [signed_zero] using h.word U a b 0 0

end Match

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
