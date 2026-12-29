import KSVacuum.RegularUpperTileSigns
import KSVacuum.RegularUpperTilePiece
import KSVacuum.RegularUpperChessFamilies

/-!
# Reflections of a supported subbox form an array with disjoint coordinate interiors
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {r s u : ℕ} (X : Cut N (2*m) (fun _ => A)) (Y : Cut M (2*n) (fun _ => B))
  (S : Cut T (2*l) (fun _ => C)) (p : r+a ≤ A) (q : s+b ≤ B) (t : u+c ≤ C)

theorem repeated_piece (D : Set (Tile a b c)) :
    repeatedEvent X Y S (piece p q t ⁻¹' D) =
      Family.event (innerFamily X a r sign p) (innerFamily Y b s sign q)
        (innerFamily S c u sign t) D := by
  ext U
  rw [repeated_iff]
  apply forall_congr'
  intro i
  rw [Set.mem_preimage,piece_mark]
  rfl

theorem in_piece {D : Set (Tile a b c)} {x : ZMod N} {y : ZMod M} {z : ZMod T}
    {U : Edge N M T → GroupQ} (h : read (N := N) (M := M) (T := T) (x+↑r) (y+↑s) (z+↑u) U ∈ D) :
    read x y z U ∈ (piece p q t ⁻¹' D) := by
  rw [Set.mem_preimage,piece_read]
  exact h

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
