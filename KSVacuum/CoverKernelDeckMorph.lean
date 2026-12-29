import KSVacuum.CoverKernelDeck
import KSVacuum.VarianceSymmetryMorph

/-!
# The deck translations preserve the rectangular mesh data
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian Hessian.Cover
variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']


def deckMorph (z : Vert n' m' l') (hz : h.parent.vertex z = 0) : MeshMorph Q Q where
  above v := v + z
  below x := x + h.shift z
  above_step _ _ := add_right_comm _ _ _
  below_step _ _ := add_right_comm _ _ _
  cell x := (h.shift_cell hz x).symm
  anchor v := (h.shift_anchor hz v).symm
  black v := by rw [h.black,h.black,h.parent.vertex_add,hz,add_zero]
  within x i := by
    rw [h.morph.within,h.morph.within]
    change P.within (h.child.vertex x) i = P.within (h.child.vertex (x+h.shift z)) i
    rw [h.child.vertex_add,h.shift_zero hz,add_zero]
  span v i := by
    rw [h.morph.span,h.morph.span]
    change P.span (h.parent.vertex v) i = P.span (h.parent.vertex (v+z)) i
    rw [h.parent.vertex_add,hz,add_zero]

def deckStar (z : Vert n' m' l') (hz : h.parent.vertex z = 0) : Q.Star ≃ Q.Star :=
  Equiv.ofBijective (h.deckMorph z hz).star (Finite.injective_iff_bijective.mp (by
    intro i j e
    have b : i.val + z = j.val + z := congrArg Subtype.val e
    exact Subtype.ext (add_right_cancel b)))

variable {z : Vert n' m' l'} (hz : h.parent.vertex z = 0)

theorem deck_top : h.parent.edge ∘ (h.deckMorph z hz).top = h.parent.edge :=
  funext fun i => h.parent.edge_add i hz

theorem deck_bottom : h.child.edge ∘ (h.deckMorph z hz).bottom = h.child.edge :=
  funext fun i => h.child.edge_add i (h.shift_zero hz)

theorem deck_star (i : Q.Star) : h.star (h.deckStar z hz i) = h.star i := by
  apply Subtype.ext
  change h.parent.vertex (i.val+z) = h.parent.vertex i.val
  rw [h.parent.vertex_add,hz,add_zero]

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
