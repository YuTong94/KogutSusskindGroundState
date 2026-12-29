import KSVacuum.VarianceSymmetryTiling
import KSVacuum.RectForestDisintegration

/-!
# Projection of replicated torus vertices and axis partitions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace ParentTiling
variable (h : ParentTiling n m l n' m' l')

theorem vertex_add (x y : Vert n' m' l') :
    h.vertex (x+y) = h.vertex x + h.vertex y := by
  simp only [vertex,Prod.fst_add,Prod.snd_add,map_add]
  rfl

theorem vertex_sub (x y : Vert n' m' l') :
    h.vertex (x-y) = h.vertex x - h.vertex y := by
  simp only [vertex,Prod.fst_sub,Prod.snd_sub,map_sub]
  rfl

theorem vertex_step (i : Fin 3) : h.vertex (step i) = step i := by
  have z {u d : ℕ} (p : u ∣ d) : ((1:ZMod d).cast:ZMod u) = 1 := map_one (ZMod.castHom p (ZMod u))
  fin_cases i <;> simp [step,vertex,z h.east,z h.north,z h.time]

theorem vertex_tip (e : Edge n' m' l') : h.vertex (tip e) = tip (h.edge e) := by
  rw [tip,vertex_add,vertex_step]
  rfl

theorem edge_outgoing (x : Vert n' m' l') (a : Port) :
    h.edge (outgoing x a) = outgoing (h.vertex x) a := by
  unfold edge outgoing
  split
  · simp only [vertex_sub,vertex_step]
  rfl

theorem vertex_surjective : Function.Surjective h.vertex := by
  rintro ⟨x,y,z⟩
  obtain ⟨a,ha⟩ := ZMod.castHom_surjective h.east x
  obtain ⟨b,hb⟩ := ZMod.castHom_surjective h.north y
  obtain ⟨d,hd⟩ := ZMod.castHom_surjective h.time z
  exact ⟨(a,b,d),Prod.ext ha (Prod.ext hb hd)⟩

end ParentTiling

/-- Replicating the mesh keeps all three infinite knot sequences and
sample positions fixed, changing only the periods. -/
structure MeshTiling (P : Mesh k N M T n m l) (Q : Mesh k N' M' T' n' m' l') : Prop where
  parent : ParentTiling n m l n' m' l'
  child : ParentTiling N M T N' M' T'
  east : Q.east.axis = P.east.axis
  north : Q.north.axis = P.north.axis
  time : Q.time.axis = P.time.axis

namespace MeshTiling
variable {a : Partition k N n} {b : Partition k N' n'}

theorem owner [NeZero N] [NeZero N'] (h : b.axis = a.axis) (c : N ∣ N') (p : n ∣ n')
    (x : ZMod N') :
    ZMod.castHom p (ZMod n) (b.owner x) = a.owner (ZMod.castHom c (ZMod N) x) := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [b.owner_cast,map_intCast,map_intCast,a.owner_cast,h]

theorem coord [NeZero N] [NeZero N'] (h : b.axis = a.axis) (c : N ∣ N') (x : ZMod N') :
    b.coord x = a.coord (ZMod.castHom c (ZMod N) x) := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [b.coord_cast,map_intCast,a.coord_cast,h]

theorem base [NeZero n] [NeZero n'] (h : b.axis = a.axis) (c : N ∣ N') (p : n ∣ n')
    (x : ZMod n') :
    ZMod.castHom c (ZMod N) (b.base x) = a.base (ZMod.castHom p (ZMod n) x) := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [b.base_cast,map_intCast,map_intCast,a.base_cast,h]

theorem length [NeZero n] [NeZero n'] (h : b.axis = a.axis) (p : n ∣ n') (x : ZMod n') :
    b.length x = a.length (ZMod.castHom p (ZMod n) x) := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [b.length_cast,map_intCast,a.length_cast,h]

variable (h : MeshTiling P Q)
theorem cell [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T'] (x : Vert N' M' T') :
    h.parent.vertex (Q.parentCell x) = P.parentCell (h.child.vertex x) :=
  Prod.ext (owner h.east h.child.east h.parent.east x.1)
    (Prod.ext (owner h.north h.child.north h.parent.north x.2.1)
      (owner h.time h.child.time h.parent.time x.2.2))

theorem anchor [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l'] (v : Vert n' m' l') :
    h.child.vertex (Q.anchor v) = P.anchor (h.parent.vertex v) :=
  Prod.ext (base h.east h.child.east h.parent.east v.1)
    (Prod.ext (base h.north h.child.north h.parent.north v.2.1)
      (base h.time h.child.time h.parent.time v.2.2))

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
