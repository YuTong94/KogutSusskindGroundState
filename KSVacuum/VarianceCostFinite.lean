import KSVacuum.VarianceRootCost

/-!
# Adding families with derivative bounds over a finite set
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : I → E → F} {K : I → ℕ → ℝ} {z : E}

theorem Costed.finsetSum (s : Finset I) (h : ∀ i ∈ s, Costed (K i) z (f i)) :
    Costed (fun n => ∑ i ∈ s, K i n) z (fun y => ∑ i ∈ s, f i y) := by
  refine ⟨ContDiffAt.sum (f := f) (fun i hi => (h i hi).smooth),fun n => ?_⟩
  have u : ∀ i ∈ s, ContDiffAt ℝ n (f i) z :=
    fun i hi => (h i hi).smooth.of_le (by simp)
  have e : (fun y => ∑ i ∈ s, f i y) = (∑ i ∈ s, f i) := by
    funext y
    exact (Finset.sum_apply _ _ _).symm
  rw [e,iteratedFDeriv_sum_apply u]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).bound n)

theorem Costed.finsetBound (s : Finset I) {B : ℕ → ℝ} (h : ∀ i ∈ s, Costed B z (f i)) :
    Costed (fun n => s.card * B n) z (fun y => ∑ i ∈ s, f i y) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Costed.finsetSum (K := fun _ => B) (f := f) s h

end KSVacuum.Perturbed.Variance.Roots
