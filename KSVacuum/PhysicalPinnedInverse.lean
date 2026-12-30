import KSVacuum.PhysicalPinnedResolvent

/-!
# An explicit bound for the resolvent away from the energy levels
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.EnergyBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ℕ ℂ E) (levels : ℕ → ℝ)

/-- If a complex parameter is at distance at least `δ` from every
level, the resolvent exists on the entire Hilbert space, with norm
at most `δ⁻¹`. -/
theorem resolvent_bound {z : ℂ} {δ : ℝ} (p : 0 < δ)
    (s : ∀ i, δ ≤ ‖z - (levels i : ℂ)‖) :
    z ∈ (operator b levels).resolventSet ∧
    ∃ R : E →L[ℂ] E, (operator b levels).resolventLM z = R.toLinearMap ∧
      ‖R‖ ≤ δ⁻¹ ∧ ∀ y i, ⟪b i,R y⟫_ℂ = (z - (levels i : ℂ))⁻¹ * ⟪b i,y⟫_ℂ := by
  have n (i : ℕ) : z - (levels i : ℂ) ≠ 0 := norm_pos_iff.mp (p.trans_le (s i))
  obtain ⟨R,hR,c⟩ := multiplier_exists b (fun i => (z - (levels i : ℂ))⁻¹)
    (inv_nonneg.mpr p.le) (by
      intro i
      rw [norm_inv]
      exact (inv_le_inv₀ (p.trans_le (s i)) p).mpr (s i))
  have g (v y : E) : (v,z • v - y) ∈ (operator b levels).graph ↔ R y = v := by
    rw [graph_iff]
    constructor
    · intro h
      apply determined b
      intro i
      rw [c,inv_mul_eq_iff_eq_mul₀ (n i),sub_mul]
      have a := h i
      rw [inner_sub_right,inner_smul_right] at a
      rw [← a,sub_sub_cancel]
    intro h i
    have a := c y i
    rw [h,eq_comm,inv_mul_eq_iff_eq_mul₀ (n i),sub_mul] at a
    rw [inner_sub_right,inner_smul_right,a,sub_sub_cancel]
  have k := inverse_graph g
  exact ⟨k.1,R,k.2,hR,c⟩

end KSVacuum.Physical.EnergyBasis
