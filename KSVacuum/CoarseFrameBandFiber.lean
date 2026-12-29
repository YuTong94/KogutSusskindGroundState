import KSVacuum.CoarseFrameBandFunctions

/-!
# Equality of the source and target child-band reconstructions with their pinned functions
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Atlas
variable {k n m l r R N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh k N M T n m l) (w : Window k)
open Neumann

variable {d : ℕ} {B C : Edge n m l → GroupQ}
  (s : ∀ τ, P.time.axis.t τ = τ*k) (sz : T = l*k) (g : Room k T l r R d)

include s sz g

theorem fiber_left (u : B ∘ read n m l R false = C ∘ read n m l R false)
    (z : (P.Scalar → ℝ) × (P.Internal → GroupQ)) :
    localField P w B z ∘ read N M T r false = leftFunction P w r C
      (Neumann.left (rightPins P r) (leftPins P r) z.1,fun i => z.2 i.val.val) := by
  unfold leftFunction localField
  refine reconstruct_eq P w s sz g u ?_ ?_
  · intro i h
    have a := insertLeft_apply (rightPins P r) (leftPins P r) (0:ℝ)
      z.1 (unpinned P g h) h
    exact congrArg (fun t => max (-w.core) (min w.core t)) a.symm
  intro i h
  have j : ¬ rightAux P r i := fun b => visible_apart P sz g b h
  exact (insertLeft_apply (rightAux P r) (leftAux P r) (1:GroupQ) z.2 j h).symm

theorem fiber_right (u : B ∘ read n m l R true = C ∘ read n m l R true)
    (z : (P.Scalar → ℝ) × (P.Internal → GroupQ)) :
    localField P w B z ∘ read N M T r true = rightFunction P w r C
      (Neumann.project (rightPins P r) z.1,fun i => z.2 i.val) := by
  unfold rightFunction localField
  refine reconstruct_eq P w s sz g u ?_ ?_
  · intro i h
    have a := insertRight_apply (rightPins P r) (0:ℝ) z.1 h
    exact congrArg (fun t => max (-w.core) (min w.core t)) a.symm
  intro i h
  exact (insertRight_apply (rightAux P r) (1:GroupQ) z.2 h).symm

end KSVacuum.Haar.Forest.Rect.Mesh.Band
