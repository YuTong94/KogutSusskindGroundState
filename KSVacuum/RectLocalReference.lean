import KSVacuum.RectLocalBlock
import KSVacuum.RectLocalForest

/-!
# The fine-to-parent and parent-to-fine support of the fixed reference
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {B C : Edge n m l → GroupQ} {U W : Edge N M T → GroupQ}

namespace Mesh

omit [NeZero n] [NeZero m] [NeZero l] in
theorem reference_agree (h : Agree (P.parentCell x) t B C) (b : r ≤ k*t) :
    Agree x r (P.reference B) (P.reference C) := by
  intro e he
  have q := h (P.parentCell e.1,e.2) (P.compress he b)
  rw [reference,reference,q]

theorem fixed_reference (e : Edge N M T) (h : Agree (P.parentCell e.1) 4 B C) :
    P.routing.fixed (P.reference B) e = P.routing.fixed (P.reference C) e :=
  P.fixed_local e (P.reference_agree h (by have := P.east.large; omega))

theorem blocked_reference (e : Edge N M T) (h : Agree e.1 (8*k+5) U W) :
    P.routing.fixed (P.reference (P.block U)) e =
      P.routing.fixed (P.reference (P.block W)) e := by
  apply P.fixed_reference
  apply P.block_around
  exact h.move (P.in_cell (x := e.1)).symm (by omega)

theorem fixed_error_local (e : Edge N M T) (h : Agree e.1 (8*k+5) U W) :
    dist (P.routing.fixed U e) (P.routing.fixed (P.reference (P.block U)) e) =
      dist (P.routing.fixed W e) (P.routing.fixed (P.reference (P.block W)) e) := by
  rw [P.fixed_local e (h.mono (by omega)),P.blocked_reference e h]

theorem child_near (a : P.Slot) : Near 1 a.1.val (P.parentCell (P.childEdge a).1) := by
  have e : Near 1 (P.anchor a.1.val) (P.childEdge a).1 := near_outgoing _
  have q := P.compress e (t := 1) (by have := P.east.large; omega)
  rwa [cell_anchor] at q

end Mesh

end KSVacuum.Haar.Forest.Rect
