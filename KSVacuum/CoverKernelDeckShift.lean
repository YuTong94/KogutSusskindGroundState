import KSVacuum.CoverKernelDeckAxis
import KSVacuum.VarianceSymmetryFree

/-!
# Matched translations by periods on the parent and child tori
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}


namespace ParentTiling
variable (h : ParentTiling n m l n' m' l')

theorem vertex_zero : h.vertex 0 = 0 := by
  simpa using h.vertex_sub 0 0

theorem vertex_neg (x : Vert n' m' l') : h.vertex (-x) = -h.vertex x := by
  simpa only [zero_sub,h.vertex_zero] using h.vertex_sub 0 x

theorem edge_add (e : Edge n' m' l') {z : Vert n' m' l'} (hz : h.vertex z = 0) :
    h.edge (e.1+z,e.2) = h.edge e := by
  simp only [edge,h.vertex_add,hz,add_zero]

end ParentTiling

namespace MeshTiling

def shift (_ : MeshTiling P Q) (z : Vert n' m' l') : Vert N' M' T' :=
  Q.anchor z - Q.anchor 0

variable (h : MeshTiling P Q) {z : Vert n' m' l'} (hz : h.parent.vertex z = 0)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l']

include hz

theorem shift_zero : h.child.vertex (h.shift z) = 0 := by
  rw [shift,h.child.vertex_sub,h.anchor,h.anchor,hz,h.parent.vertex_zero,sub_self]

theorem shift_anchor (v : Vert n' m' l') :
    Q.anchor (v+z) = Q.anchor v + h.shift z := by
  obtain ⟨a,b⟩ := Prod.mk.inj hz
  obtain ⟨b,c⟩ := Prod.mk.inj b
  exact Prod.ext (base_add h.east h.parent.east a v.1)
    (Prod.ext (base_add h.north h.parent.north b v.2.1)
      (base_add h.time h.parent.time c v.2.2))

theorem shift_neg : h.shift (-z) = -h.shift z := by
  have s := h.shift_anchor hz (-z)
  rw [neg_add_cancel] at s
  change Q.anchor (-z) - Q.anchor 0 = _
  rw [s]
  abel

theorem shift_cell [NeZero N'] [NeZero M'] [NeZero T'] (x : Vert N' M' T') :
    Q.parentCell (x+h.shift z) = Q.parentCell x + z := by
  obtain ⟨a,b⟩ := Prod.mk.inj hz
  obtain ⟨b,c⟩ := Prod.mk.inj b
  exact Prod.ext (owner_add h.east h.parent.east a x.1)
    (Prod.ext (owner_add h.north h.parent.north b x.2.1)
      (owner_add h.time h.parent.time c x.2.2))

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
