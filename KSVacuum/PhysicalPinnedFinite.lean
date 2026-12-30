import KSVacuum.PhysicalPinnedMultiplier
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Finite mode ranges give compact operators
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.EnergyBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ℕ ℂ E) (levels : ℕ → ℝ)

theorem compact_finite (T : E →L[ℂ] E) (s : Finset ℕ)
    (h : ∀ v i, i ∉ s → ⟪b i,T v⟫_ℂ = 0) : IsCompactOperator T := by
  have e (v : E) : T v = ∑ i ∈ s, ⟪b i,T v⟫_ℂ • b i := by
    conv_lhs => rw [← (b.hasSum_repr (T v)).tsum_eq]
    simp only [b.repr_apply_apply]
    exact tsum_eq_sum fun i hi => by rw [h v i hi,zero_smul]
  have c (a : Finset ℕ) : IsCompactOperator (fun v => ∑ i ∈ a, ⟪b i,T v⟫_ℂ • b i) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact isCompactOperator_zero
    | @insert i a hi ih =>
      simp only [sum_insert hi]
      have u := isCompactOperator_of_locallyCompactSpace_dom ((innerSL ℂ (b i)).comp T)
      have k := u.continuous_comp (g := fun r : ℂ => r • b i)
        (continuous_id.smul continuous_const)
      exact k.add ih
  exact (funext e).symm ▸ c s

end KSVacuum.Physical.EnergyBasis
