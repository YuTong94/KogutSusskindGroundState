import KSVacuum.CoverKernelDeckShift
import KSVacuum.CoverKernelResidual

/-!
# Deck permutations of the physical free coordinates and transitivity on fibres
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


def moved (z : Vert n' m' l') (hz : h.parent.vertex z = 0)
    (i : Q.Residual) : Q.Residual := by
  let y : Edge N' M' T' := (i.val.val.1 + h.shift z,i.val.val.2)
  have e : h.child.edge y = h.child.edge i.val.val := h.child.edge_add _ (h.shift_zero hz)
  let p : Q.Free := ⟨y,by rw [h.used,e,← h.used]; exact i.val.property⟩
  refine ⟨p,?_⟩
  rw [Q.starLink_iff]
  change ¬Q.reserved y
  rw [h.reserved,e,← h.reserved,← Q.starLink_iff]
  exact i.property

def deckResidual (z : Vert n' m' l') (hz : h.parent.vertex z = 0) :
    Q.Residual ≃ Q.Residual :=
  Equiv.ofBijective (h.moved z hz) (Finite.injective_iff_bijective.mp (by
    intro i j b
    have e : (i.val.val.1 + h.shift z,i.val.val.2) =
        (j.val.val.1 + h.shift z,j.val.val.2) :=
      congrArg (fun t : Q.Residual => t.val.val) b
    obtain ⟨s,r⟩ := Prod.mk.inj e
    exact Subtype.ext (Subtype.ext (Prod.ext (add_right_cancel s) r))))

def deck (z : Vert n' m' l') (hz : h.parent.vertex z = 0) : Q.Scalar ≃ Q.Scalar :=
  Equiv.prodCongr (h.deckResidual z hz) (Equiv.refl _)

variable {z : Vert n' m' l'} (hz : h.parent.vertex z = 0)

theorem deck_address (i : Q.Residual) :
    Q.address (h.deckResidual z hz i) = Q.address i + z :=
  h.shift_cell hz i.val.val.1

theorem deck_location (i : Q.Scalar) :
    Q.location (h.deck z hz i) = Q.location i + z :=
  h.deck_address hz i.1

theorem deck_residual (i : Q.Residual) :
    h.residual (h.deckResidual z hz i) = h.residual i :=
  Subtype.ext (Subtype.ext (h.child.edge_add i.val.val (h.shift_zero hz)))

theorem deck_scalar (i : Q.Scalar) : h.scalar (h.deck z hz i) = h.scalar i :=
  Prod.ext (h.deck_residual hz i.1) rfl

theorem deck_transitive {i j : Q.Scalar} (e : h.scalar i = h.scalar j) :
    ∃ (z : Vert n' m' l') (hz : h.parent.vertex z = 0), h.deck z hz i = j := by
  let z := Q.location j - Q.location i
  have hz : h.parent.vertex z = 0 := by
    unfold z
    rw [h.parent.vertex_sub,h.location,h.location,e,sub_self]
  refine ⟨z,hz,h.scalar_unique ?_ ((h.deck_scalar hz i).trans e)⟩
  rw [h.deck_location]
  unfold z
  abel

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
