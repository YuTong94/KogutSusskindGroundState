import KSVacuum.CoverKernelResidual
import KSVacuum.VarianceRootCells

/-!
# Projection of all raw, Haar and determinant roots through one physical parent cell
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


def raw : Q.RawRoot → P.RawRoot := Sum.map h.child.vertex (Sum.map h.star h.residual)

def bulk : Q.BulkRoot → P.BulkRoot := Sum.map h.raw h.residual

theorem raw_cell (i : Q.RawRoot) :
    h.parent.vertex (Q.rawCell i) = P.rawCell (h.raw i) := by
  rcases i with i | i | i
  · exact h.cell i
  · rfl
  exact h.address i

theorem raw_unique {i j : Q.RawRoot} (a : Q.rawCell i = Q.rawCell j) (b : h.raw i = h.raw j) :
    i = j := by
  rcases i with i|i|i <;> rcases j with j|j|j <;> simp [raw] at b ⊢
  · exact h.child_unique a b
  · exact Subtype.ext a
  exact h.residual_unique a b

theorem raw_exists (i : P.RawRoot) (v : Vert n' m' l') (a : P.rawCell i = h.parent.vertex v) :
    ∃ j : Q.RawRoot, Q.rawCell j = v ∧ h.raw j = i := by
  rcases i with i|i|i
  · obtain ⟨x,s,u⟩ := h.child_exists i v a
    exact ⟨.inl x,s,congrArg Sum.inl u⟩
  · change i.val = h.parent.vertex v at a
    have p : Q.black v = true := by rw [h.black,← a]; exact i.property
    exact ⟨.inr (.inl ⟨v,p⟩),rfl,congrArg Sum.inr (congrArg Sum.inl (Subtype.ext a.symm))⟩
  obtain ⟨x,s,u⟩ := h.residual_exists i v a
  exact ⟨.inr (.inr x),s,congrArg Sum.inr (congrArg Sum.inr u)⟩

theorem bulk_inl (P : Mesh k N M T n m l) (i : P.RawRoot) :
    P.bulkCell (.inl i) = P.rawCell i :=
  P.representative_location _

theorem bulk_cell (i : Q.BulkRoot) :
    h.parent.vertex (Q.bulkCell i) = P.bulkCell (h.bulk i) := by
  rcases i with i|i
  · rw [bulk_inl]
    exact (h.raw_cell i).trans (bulk_inl P (h.raw i)).symm
  exact h.address i

theorem bulk_unique {i j : Q.BulkRoot} (a : Q.bulkCell i = Q.bulkCell j)
    (b : h.bulk i = h.bulk j) : i = j := by
  rcases i with i|i <;> rcases j with j|j <;> simp [bulk] at b ⊢
  · rw [bulk_inl,bulk_inl] at a
    exact h.raw_unique a b
  exact h.residual_unique a b

theorem bulk_exists (i : P.BulkRoot) (v : Vert n' m' l') (a : P.bulkCell i = h.parent.vertex v) :
    ∃ j : Q.BulkRoot, Q.bulkCell j = v ∧ h.bulk j = i := by
  rcases i with i|i
  · rw [bulk_inl] at a
    obtain ⟨x,s,u⟩ := h.raw_exists i v a
    exact ⟨.inl x,(bulk_inl Q x).trans s,congrArg Sum.inl u⟩
  obtain ⟨x,s,u⟩ := h.residual_exists i v a
  exact ⟨.inr x,s,congrArg Sum.inr u⟩

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
