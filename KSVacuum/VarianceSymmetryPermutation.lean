import KSVacuum.VarianceSymmetryAdjacent
import Mathlib.GroupTheory.Perm.Sign

/-!
# Finite differentiability suffices for the permutation symmetry of every Taylor tensor
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

def jetInvariants {E F : Type} {d : ℕ} (T : (Fin d → E) → F) :
    Submonoid (Equiv.Perm (Fin d)) where
  carrier := {σ | ∀ m, T (m ∘ σ) = T m}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb m
    exact (hb (m ∘ a)).trans (ha m)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {d : ℕ}


/-- The real finite-order version uses adjacent swaps, without any
analyticity hypothesis on the chart. -/
theorem jet_permutations (h : ContDiffAt ℝ d f x) (m : Fin d → E) (σ : Equiv.Perm (Fin d)) :
    iteratedFDeriv ℝ d f x (m ∘ σ) = iteratedFDeriv ℝ d f x m := by
  cases d with
  | zero => rw [show m ∘ σ = m by funext i; exact Fin.elim0 i]
  | succ d =>
    let T : (Fin (d+1) → E) → F := iteratedFDeriv ℝ (d+1) f x
    have a : (⊤ : Submonoid (Equiv.Perm (Fin (d+1)))) ≤ jetInvariants T := by
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ d]
      apply Submonoid.closure_le.mpr
      rintro _ ⟨i,rfl⟩
      exact fun y => jet_adjacent h y i
    have b : σ ∈ jetInvariants T := a (by simp)
    exact b m

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {I : Type} [Fintype I] (pick : Energy.Lattice → Index → Option I)
  (G : Energy.Lattice → (I → Color) → ℝ) (v : Energy.Lattice)

theorem jetTensor_permute (h : ContDiffAt ℝ d (G v) 0) (q : Slots d) (σ : Equiv.Perm (Fin d)) :
    jetTensor pick G d v (q ∘ σ) = jetTensor pick G d v q :=
  congrArg (fun y => y / (d.factorial:ℝ)) (jet_permutations h
    (fun i => insertColour (pick v (q i).1) (axis (q i).2)) σ)

end KSVacuum.Haar.Forest.Rect.Mesh
