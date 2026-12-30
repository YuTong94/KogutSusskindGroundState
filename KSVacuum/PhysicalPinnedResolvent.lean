import KSVacuum.PhysicalPinnedMultiplier
import Mathlib.LinearAlgebra.Resolvent

/-!
# The bounded inverse of the shifted physical operator
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.EnergyBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ℕ ℂ E) (levels : ℕ → ℝ)

/-- The graph of the inverse determines the resolvent of a partial
linear map, with the convention `z - H` used by Mathlib. -/
theorem inverse_graph {H : E →ₗ.[ℂ] E} {z : ℂ} {R : E →L[ℂ] E}
    (h : ∀ v y, (v,z • v - y) ∈ H.graph ↔ R y = v) :
    z ∈ H.resolventSet ∧ H.resolventLM z = R.toLinearMap := by
  have a (v : H.domain) : R (z • (v:E) - H v) = v := by
    rw [← h,sub_sub_cancel]
    exact H.mem_graph v
  have s (y : E) : (R y,z • R y - y) ∈ H.graph := (h _ _).mpr rfl
  have hz : z ∈ H.resolventSet := by
    constructor
    · intro v w hv
      apply Subtype.ext
      change z • (v:E) + -H v = z • (w:E) + -H w at hv
      rw [← sub_eq_add_neg,← sub_eq_add_neg] at hv
      exact (a v).symm.trans ((congrArg R hv).trans (a w))
    intro y
    obtain ⟨v,hv,e⟩ := (LinearPMap.mem_graph_iff _).mp (s y)
    change (v:E) = R y at hv
    change H v = z • R y - y at e
    refine ⟨v,?_⟩
    change z • (v:E) + -H v = y
    rw [← sub_eq_add_neg,hv,e,sub_sub_cancel]
  refine ⟨hz,?_⟩
  ext y
  have b := LinearPMap.smul_resolventLM_apply_sub_apply hz y
  have r := a ⟨_,LinearPMap.resolventLM_apply_mem_domain hz y⟩
  rw [b] at r
  exact r.symm

theorem not_resolvent (i : ℕ) :
    (levels i : ℂ) ∉ (operator b levels).resolventSet := by
  intro h
  obtain ⟨v,hv,e⟩ := (LinearPMap.mem_graph_iff _).mp (mode b levels i)
  change (v:E) = b i at hv
  change operator b levels v = (levels i : ℂ) • b i at e
  have a := LinearPMap.resolventLM_apply_eq h v.property
    (show (levels i : ℂ) • (v:E) - operator b levels v = 0 by rw [hv,e,sub_self])
  rw [map_zero,hv] at a
  exact b.orthonormal.ne_zero i a.symm

end KSVacuum.Physical.EnergyBasis
