import KSVacuum.VarianceSymmetryFree
import KSVacuum.RectHessianGrid
import KSVacuum.CoverKernelFiniteLog

/-!
# Physical residual and scalar projections are bijective on each parent cell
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


def residual (i : Q.Residual) : P.Residual :=
  ⟨h.free i.val,fun t => i.property ((Q.starLink_iff i.val).mpr
    ((h.reserved i.val.val).mpr ((P.starLink_iff (h.free i.val)).mp t)))⟩

def scalar (i : Q.Scalar) : P.Scalar := (h.residual i.1,i.2)

theorem address (i : Q.Residual) :
    h.parent.vertex (Q.address i) = P.address (h.residual i) :=
  h.cell i.val.val.1

theorem location (i : Q.Scalar) :
    h.parent.vertex (Q.location i) = P.location (h.scalar i) :=
  h.address i.1

theorem residual_unique {i j : Q.Residual} (a : Q.address i = Q.address j)
    (b : h.residual i = h.residual j) : i = j := by
  have e : h.child.edge i.val.val = h.child.edge j.val.val :=
    congrArg (fun t : P.Residual => t.val.val) b
  exact Subtype.ext (Subtype.ext (Prod.ext (h.child_unique a (congrArg Prod.fst e))
    (congrArg (fun a : Edge N M T => a.2) e)))

theorem scalar_unique {i j : Q.Scalar} (a : Q.location i = Q.location j)
    (b : h.scalar i = h.scalar j) : i = j :=
  Prod.ext (h.residual_unique a (congrArg Prod.fst b)) (congrArg (fun a : P.Scalar => a.2) b)

theorem residual_exists (i : P.Residual) (v : Vert n' m' l')
    (a : P.address i = h.parent.vertex v) :
    ∃ j : Q.Residual, Q.address j = v ∧ h.residual j = i := by
  obtain ⟨x,z,t⟩ := h.child_exists i.val.val.1 v a
  let y : Edge N' M' T' := (x,i.val.val.2)
  have e : h.child.edge y = i.val.val := Prod.ext t rfl
  let p : Q.Free := ⟨y,fun r => i.val.property (e ▸ (h.used y).mp r)⟩
  have b : ¬Chosen Q.starLink p := by
    intro r
    apply i.property
    rw [P.starLink_iff,← e]
    exact (h.reserved y).mp ((Q.starLink_iff p).mp r)
  exact ⟨⟨p,b⟩,z,Subtype.ext (Subtype.ext e)⟩

theorem scalar_exists (i : P.Scalar) (v : Vert n' m' l')
    (a : P.location i = h.parent.vertex v) :
    ∃ j : Q.Scalar, Q.location j = v ∧ h.scalar j = i := by
  obtain ⟨j,c,b⟩ := h.residual_exists i.1 v a
  exact ⟨(j,i.2),c,Prod.ext b rfl⟩

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
