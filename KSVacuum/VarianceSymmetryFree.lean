import KSVacuum.VarianceSymmetryPorts
import KSVacuum.VarianceSymmetryFibers

/-!
# Projection preserves forest branches and the free and reserved links
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]

/-- Only the two endpoints can route through a given positively oriented link.
The two alternatives distinguish black and white cells. -/
theorem used_cases (P : Mesh k N M T n m l) (e : Edge N M T) :
    P.routing.used e ↔
      (P.height e.1 ≠ 0 ∧ P.blackCell e.1 = true ∧ e.2 = 0) ∨
      (P.height (tip e) ≠ 0 ∧ P.blackCell (tip e) = false ∧ P.backDir (tip e) = e.2) := by
  constructor
  · rintro ⟨⟨x,hx⟩,h⟩
    change P.link x = e at h
    subst e
    cases u : P.blackCell x
    · right
      simpa [Mesh.link,Mesh.parent,u,tip] using
        (show P.height x ≠ 0 ∧ P.blackCell x = false ∧ P.backDir x = P.backDir x from ⟨hx,u,rfl⟩)
    left
    simpa [Mesh.link,u] using (show P.height x ≠ 0 from hx)
  rintro (⟨a,b,c⟩ | ⟨a,b,c⟩)
  · refine ⟨⟨e.1,a⟩,?_⟩
    change P.link e.1 = e
    rw [Mesh.link,ite_eq_left b]
    exact Prod.ext rfl c.symm
  refine ⟨⟨tip e,a⟩,?_⟩
  change P.link (tip e) = e
  rw [Mesh.link,Mesh.parent,b,c]
  simp [tip]

variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

theorem used (e : Edge N' M' T') : Q.routing.used e ↔ P.routing.used (h.child.edge e) := by
  simp only [used_cases,h.height,h.blackCell,h.backDir,h.child.vertex_tip]
  rfl

def free (e : Q.Free) : P.Free := ⟨h.child.edge e.val,fun t => e.property ((h.used e.val).mpr t)⟩

theorem free_starLink (s : Q.Slot) : h.free (Q.starLink s) = P.starLink (h.slot s) :=
  Subtype.ext (h.childEdge s)

theorem free_surjective : Function.Surjective h.free := by
  rintro ⟨⟨x,i⟩,b⟩
  obtain ⟨y,rfl⟩ := h.child.vertex_surjective x
  exact ⟨⟨(y,i),fun t => b ((h.used (y,i)).mp t)⟩,rfl⟩

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
