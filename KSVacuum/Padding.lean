import KSVacuum.WeightedSelection

/-!
# Padding the coefficient sum to two with cancelling unitaries
-/

noncomputable section
open Finset
namespace KSVacuum.LCU

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type} [Fintype ι] {w : ι → ℝ} {u : ι → E →L[ℂ] E}

def pad (w : ι → ℝ) : ι ⊕ Bool → ℝ :=
  Sum.elim w fun _ => (2-∑ i, w i)/2

def cancelPair (u : ι → E →L[ℂ] E) : ι ⊕ Bool → E →L[ℂ] E :=
  Sum.elim u fun b => if b then 1 else -1

theorem pad_nonneg (h : ∀ i, 0 ≤ w i) (he : ∑ i, w i ≤ 2) (i : ι ⊕ Bool) :
    0 ≤ pad w i := by
  cases i with
  | inl i => exact h i
  | inr i => exact div_nonneg (sub_nonneg.mpr he) (by norm_num : (0:ℝ) ≤ 2)

theorem pad_total (w : ι → ℝ) : ∑ i, pad w i = 2 := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [pad,Sum.elim_inl,Sum.elim_inr]
  ring

omit [Fintype ι] in
theorem pair_unitary (h : ∀ i, u i ∈ unitary (E →L[ℂ] E)) (i : ι ⊕ Bool) :
    cancelPair u i ∈ unitary (E →L[ℂ] E) := by
  rcases i with i|(_|_)
  · exact h i
  · exact neg_unitary (unitary _).one_mem
  · exact (unitary _).one_mem

omit [CompleteSpace E] in
theorem padded (w : ι → ℝ) (u : ι → E →L[ℂ] E) :
    combine (pad w) (cancelPair u) = combine w u := by
  rw [combine,Fintype.sum_sum_type,Fintype.sum_bool]
  simp [pad,cancelPair,combine]

end KSVacuum.LCU
