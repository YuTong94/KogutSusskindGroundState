import KSVacuum.VarianceSymmetryMeshes

/-!
# Every copy of a parent cell contains each corresponding child site exactly once
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable {a : Partition k N n} {b : Partition k N' n'}
variable [NeZero N] [NeZero N'] [NeZero n']

theorem site_unique (f : b.axis = a.axis) (c : N ∣ N') {x y : ZMod N'}
    (p : b.owner x = b.owner y)
    (q : ZMod.castHom c (ZMod N) x = ZMod.castHom c (ZMod N) y) : x = y := by
  have s : b.coord x = b.coord y := by rw [coord f c,coord f c,q]
  exact (b.reconstruct x).symm.trans (by rw [p,s,b.reconstruct])

theorem site_exists [NeZero n] (f : b.axis = a.axis) (c : N ∣ N') (p : n ∣ n')
    (x : ZMod N) (v : ZMod n') (t : a.owner x = ZMod.castHom p (ZMod n) v) :
    ∃ y : ZMod N', b.owner y = v ∧ ZMod.castHom c (ZMod N) y = x := by
  have r : a.coord x < b.length v := by rw [length f p,← t]; exact a.below x
  refine ⟨b.base v + a.coord x,(b.decode v r).1,?_⟩
  rw [map_add,base f c p,map_natCast,← t,a.reconstruct]

variable [NeZero M] [NeZero T] [NeZero M'] [NeZero T'] [NeZero m'] [NeZero l']

theorem child_unique {x y : Vert N' M' T'} (a : Q.parentCell x = Q.parentCell y)
    (b : h.child.vertex x = h.child.vertex y) : x = y := by
  simp only [parentCell,ParentTiling.vertex,Prod.mk.injEq] at a b
  exact Prod.ext (site_unique h.east h.child.east a.1 b.1)
    (Prod.ext (site_unique h.north h.child.north a.2.1 b.2.1)
      (site_unique h.time h.child.time a.2.2 b.2.2))

theorem child_exists [NeZero n] [NeZero m] [NeZero l] (x : Vert N M T) (v : Vert n' m' l')
    (a : P.parentCell x = h.parent.vertex v) :
    ∃ y : Vert N' M' T', Q.parentCell y = v ∧ h.child.vertex y = x := by
  simp only [parentCell,ParentTiling.vertex,Prod.mk.injEq] at a
  obtain ⟨u,hu,gu⟩ := site_exists h.east h.child.east h.parent.east x.1 v.1 a.1
  obtain ⟨w,hw,gw⟩ := site_exists h.north h.child.north h.parent.north x.2.1 v.2.1 a.2.1
  obtain ⟨z,hz,gz⟩ := site_exists h.time h.child.time h.parent.time x.2.2 v.2.2 a.2.2
  exact ⟨(u,w,z),Prod.ext hu (Prod.ext hw hz),Prod.ext gu (Prod.ext gw gz)⟩

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
