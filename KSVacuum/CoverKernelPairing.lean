import KSVacuum.CoverKernelMatching
import KSVacuum.CoverKernelBulk
import KSVacuum.CoverKernelApart
import KSVacuum.VarianceSymmetryNear

/-!
# Matching the physical scalar and root labels on two covers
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

open Hessian.Cover.Compare

variable {L : ℕ} (s : FitsWindow n m l L)
include s

theorem scalar_pairing : Pairing P.scalarGrid Q.scalarGrid h.scalar h.scalar id id L := by
  refine ⟨?_,?_,h.scalar_window s⟩
  · intro i j
    change (Grid.torus n m l).d (P.location (h.scalar i)) (P.location (h.scalar j)) ≤ _
    rw [← h.location,← h.location]
    exact h.parent.distance _ _
  intro i x
  obtain ⟨v,a,b⟩ := h.parent.lift_near (Q.location i) (P.location x)
  obtain ⟨j,c,e⟩ := h.scalar_exists x v a.symm
  refine ⟨j,e,?_⟩
  change (Grid.torus n' m' l').d (Q.location i) (Q.location j) ≤
    (Grid.torus n m l).d (P.location (h.scalar i)) (P.location x)
  rw [c,← h.location]
  exact b

theorem bulk_pairing : Pairing P.scalarGrid Q.scalarGrid h.scalar h.bulk
    P.bulkRootLabel Q.bulkRootLabel L := by
  constructor
  · intro i j
    change (Grid.torus n m l).d (P.location (h.scalar i)) (P.bulkCell (h.bulk j)) ≤ _
    rw [← h.location,← h.bulk_cell]
    exact h.parent.distance _ _
  · intro i x
    obtain ⟨v,a,b⟩ := h.parent.lift_near (Q.location i) (P.bulkCell x)
    obtain ⟨j,c,e⟩ := h.bulk_exists x v a.symm
    refine ⟨j,e,?_⟩
    change (Grid.torus n' m' l').d (Q.location i) (Q.bulkCell j) ≤
      (Grid.torus n m l).d (P.location (h.scalar i)) (P.bulkCell x)
    rw [c,← h.location]
    exact b
  intro y z e d
  have m : (L:ℝ) ≤ Sheets.shortest n m l := by
    rw [Nat.cast_le]
    unfold FitsWindow at s
    unfold Sheets.shortest
    omega
  refine m.trans (h.parent.apart (Q.bulkCell y) (Q.bulkCell z) ?_ ?_)
  · rw [h.bulk_cell,h.bulk_cell,e]
  exact fun t => d (h.bulk_unique t e)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
