import KSVacuum.VarianceSymmetryFree
import KSVacuum.RectFiberLinks

/-!
# Maps preserving oriented cells, including both deck motions and quotients
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

/-- A pair of maps between parent and child tori compatible with all chart data. -/
structure MeshMorph (P : Mesh k N M T n m l) (Q : Mesh k N' M' T' n' m' l') where
  above : Vert n' m' l' → Vert n m l
  below : Vert N' M' T' → Vert N M T
  above_step : ∀ v i, above (v + step i) = above v + step i
  below_step : ∀ x i, below (x + step i) = below x + step i
  cell : ∀ x, above (Q.parentCell x) = P.parentCell (below x)
  anchor : ∀ v, below (Q.anchor v) = P.anchor (above v)
  black : ∀ v, Q.black v = P.black (above v)
  within : ∀ x i, Q.within x i = P.within (below x) i
  span : ∀ v i, Q.span v i = P.span (above v) i

namespace MeshMorph
variable (F : MeshMorph P Q)

def top (e : Edge n' m' l') : Edge n m l := (F.above e.1,e.2)
def bottom (e : Edge N' M' T') : Edge N M T := (F.below e.1,e.2)

theorem above_back (v : Vert n' m' l') (i : Fin 3) :
    F.above (v - step i) = F.above v - step i := by
  rw [eq_sub_iff_add_eq,← F.above_step,sub_add_cancel]

theorem below_back (x : Vert N' M' T') (i : Fin 3) :
    F.below (x - step i) = F.below x - step i := by
  rw [eq_sub_iff_add_eq,← F.below_step,sub_add_cancel]

def star (s : Q.Star) : P.Star := ⟨F.above s.val,(F.black s.val) ▸ s.property⟩

def slot (s : Q.Slot) : P.Slot := (F.star s.1,s.2)

theorem childEdge (s : Q.Slot) : F.bottom (Q.childEdge s) = P.childEdge (F.slot s) := by
  rcases s with ⟨s,i,b⟩
  cases b
  · exact Prod.ext (F.anchor s.val) rfl
  exact Prod.ext ((F.below_back (Q.anchor s.val) i).trans
    (congrArg (fun x => x - step i) (F.anchor s.val))) rfl

theorem travel (v : Vert n' m' l') (p : Port) : Q.travel v p = P.travel (F.above v) p := by
  simp only [Mesh.travel,F.span,F.above_back]

theorem crosses (x : Vert N' M' T') (i : Fin 3) :
    Q.Crosses x i ↔ P.Crosses (F.below x) i := by
  simp only [Mesh.Crosses,F.span,F.within,F.cell]

end MeshMorph

namespace MeshTiling
variable (h : MeshTiling P Q)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

def morph : MeshMorph P Q where
  above := h.parent.vertex
  below := h.child.vertex
  above_step v i := by rw [h.parent.vertex_add,h.parent.vertex_step]
  below_step x i := by rw [h.child.vertex_add,h.child.vertex_step]
  cell := h.cell
  anchor := h.anchor
  black := h.black
  within x i := by
    simp only [Mesh.within,coord h.east h.child.east,coord h.north h.child.north,coord h.time h.child.time]
    rfl
  span v i := by
    simp only [Mesh.span,length h.east h.parent.east,length h.north h.parent.north,length h.time h.parent.time]
    rfl

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
