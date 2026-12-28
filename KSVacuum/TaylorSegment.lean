import KSVacuum.TaylorWords

/-!
# An explicit amplified Taylor segment

The prepared state encodes a length and an ordered word, plus the
two cancelling branches. The segment takes three calls to selection
or its inverse and two reflections about the prepared subspace.
-/

noncomputable section
open Finset
namespace KSVacuum.LCU

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type} [Fintype ι]

structure Segment (ι E : Type) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  w : ι → ℝ
  u : ι → E →L[ℂ] E
  nonneg : ∀ i, 0 ≤ w i
  unit : ∀ i, u i ∈ unitary (E →L[ℂ] E)
  budget : ∑ i, w i ≤ Real.log 2

namespace Segment

variable (s : Segment ι E) (k : ℕ)

def generator := combine s.w s.u
def exactOp := NormedSpace.exp s.generator

abbrev Space (ι E : Type) [Fintype ι] [NormedAddCommGroup E] (k : ℕ) :=
  Work (Label ι k ⊕ Bool) E

def init : E →ₗᵢ[ℂ] Space ι E k :=
  embed E (pad_nonneg (coefficient_pos s.nonneg k) (coefficient_budget s.nonneg s.budget k))
    (pad_total _)

variable [FiniteDimensional ℂ E]

def selection : Space ι E k →L[ℂ] Space ι E k := select (cancelPair (gate s.u k))

theorem selection_unitary : s.selection k ∈ unitary (Space ι E k →L[ℂ] Space ι E k) :=
  selected (pair_unitary (gate_unitary s.unit k))

theorem selection_block : sandwich (s.init k) (s.selection k) = (1/2:ℂ) • taylor s.generator k := by
  rw [init,selection,weighted_block,padded,taylor_combination,generator]

def circuit : Space ι E k →L[ℂ] Space ι E k :=
  amplify (project (s.init k)) (s.selection k)

theorem circuit_unitary : s.circuit k ∈ unitary (Space ι E k →L[ℂ] Space ι E k) :=
  amplified_unitary (project_sq _) (project_star _) (s.selection_unitary k)

theorem circuit_block (he : s.exactOp ∈ unitary (E →L[ℂ] E)) :
    ‖sandwich (s.init k) (s.circuit k) - s.exactOp‖ ≤ 15*(1/2:ℝ)^k := by
  have hb : ‖s.generator‖ ≤ Real.log 2 := (combination_bound s.nonneg s.unit).trans s.budget
  apply block_error _ he (s.selection_unitary k)
  rw [selection_block,← smul_sub,norm_smul,exactOp]
  have h : ‖(1/2:ℂ)‖ = (1/2:ℝ) := by norm_num
  rw [h]
  linarith only [taylor_error hb k]

theorem circuit_vector (he : s.exactOp ∈ unitary (E →L[ℂ] E)) (v : E) :
    ‖s.circuit k (s.init k v)-s.init k (s.exactOp v)‖ ≤ Real.sqrt (30*(1/2:ℝ)^k)*‖v‖ := by
  rw [show 30*(1/2:ℝ)^k = 2*(15*(1/2:ℝ)^k) by ring]
  exact leakage _ he (s.circuit_unitary k) (s.circuit_block k he) v

end Segment
end KSVacuum.LCU
