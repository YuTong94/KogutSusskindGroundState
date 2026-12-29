import KSVacuum.VarianceSymmetryMeshes

/-!
# Cells, stars and boundary ports of a repeated mesh
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

theorem parity (v : Vert n' m' l') : Q.parity v = P.parity (h.parent.vertex v) := by
  simp only [Mesh.parity, ParentTiling.vertex, ← RingHom.comp_apply, ZMod.castHom_comp]

theorem black (v : Vert n' m' l') : Q.black v = P.black (h.parent.vertex v) := by
  simp only [Mesh.black,h.parity]

def star (s : Q.Star) : P.Star := ⟨h.parent.vertex s.val,(h.black s.val) ▸ s.property⟩

def slot (s : Q.Slot) : P.Slot := (h.star s.1,s.2)

theorem parentEdge (s : Q.Slot) : h.parent.edge (Q.parentEdge s) = P.parentEdge (h.slot s) :=
  h.parent.edge_outgoing _ _

theorem starSlot (e : Edge n' m' l') : h.slot (Q.starSlot e) = P.starSlot (h.parent.edge e) := by
  rw [← Q.parent_slot e,h.parentEdge,P.slot_parent,Q.slot_parent]

theorem childEdge [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l'] (s : Q.Slot) :
    h.child.edge (Q.childEdge s) = P.childEdge (h.slot s) := by
  rw [Mesh.childEdge,h.child.edge_outgoing,h.anchor]
  rfl

variable [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T']

theorem blackCell (x : Vert N' M' T') : Q.blackCell x = P.blackCell (h.child.vertex x) := by
  rw [Mesh.blackCell,h.black,h.cell]
  rfl

theorem rooted (x : Vert N' M' T') : Q.rooted x ↔ P.rooted (h.child.vertex x) := by
  rw [Mesh.rooted,coord h.east h.child.east,coord h.north h.child.north,coord h.time h.child.time]
  rfl

theorem onBlack (x : Vert N' M' T') : Q.onBlack x ↔ P.onBlack (h.child.vertex x) := by
  rw [Mesh.onBlack,h.rooted,h.blackCell]
  rfl

theorem reserved (e : Edge N' M' T') : Q.reserved e ↔ P.reserved (h.child.edge e) := by
  rw [Mesh.reserved,h.onBlack,h.onBlack,h.child.vertex_tip]
  rfl

omit [NeZero T] [NeZero T'] in
theorem backDir (x : Vert N' M' T') : Q.backDir x = P.backDir (h.child.vertex x) := by
  rw [Mesh.backDir,coord h.east h.child.east,coord h.north h.child.north]
  rfl

theorem parent_vertex (x : Vert N' M' T') : h.child.vertex (Q.parent x) = P.parent (h.child.vertex x) := by
  rw [Mesh.parent,h.blackCell,h.backDir,Mesh.parent]
  split
  · rw [h.child.vertex_add,h.child.vertex_step]
  rw [h.child.vertex_sub,h.child.vertex_step]

theorem link (x : Vert N' M' T') : h.child.edge (Q.link x) = P.link (h.child.vertex x) := by
  rw [Mesh.link,h.blackCell,h.backDir,Mesh.link]
  split
  · rfl
  exact Prod.ext (h.parent_vertex x) rfl

theorem height [NeZero n] [NeZero n'] (x : Vert N' M' T') :
    Q.height x = P.height (h.child.vertex x) := by
  simp only [Mesh.height,coord h.east h.child.east,coord h.north h.child.north,
    coord h.time h.child.time,h.blackCell,length h.east h.parent.east,
    owner h.east h.child.east h.parent.east]
  rfl

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
