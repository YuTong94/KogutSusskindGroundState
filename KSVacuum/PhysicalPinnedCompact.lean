import KSVacuum.PhysicalPinnedFinite
import KSVacuum.PhysicalPinnedSpectrum

/-!
# Compactness of the resolvent on the physical Hilbert space
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.EnergyBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ℕ ℂ E) (levels : ℕ → ℝ)

variable [CompleteSpace E]

theorem compact_multiplier (T : E →L[ℂ] E) (f : ℕ → ℂ)
    (h : ∀ v i, ⟪b i,T v⟫_ℂ = f i * ⟪b i,v⟫_ℂ)
    (t : Tendsto (fun i => ‖f i‖) atTop (𝓝 0)) : IsCompactOperator T := by
  suffices a : T ∈ closure {R : E →L[ℂ] E | IsCompactOperator R} by
    rw [isClosed_setOfPred_isCompactOperator.closure_eq] at a
    exact a
  apply Metric.mem_closure_iff.mpr
  intro ε p
  obtain ⟨k,hk⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (half_pos p)))
  obtain ⟨A,ha,u⟩ := multiplier_exists b (fun i => if k ≤ i then f i else 0)
    (half_pos p).le (by
      intro i
      split_ifs with hi
      · exact (hk i hi).le
      rw [norm_zero]
      exact (half_pos p).le)
  refine ⟨T-A,compact_finite b (T-A) (range k) ?_,?_⟩
  · intro v i hi
    rw [mem_range,not_lt] at hi
    change ⟪b i,T v - A v⟫_ℂ = 0
    rw [inner_sub_right,h,u,ite_eq_left hi,sub_self]
  rw [dist_eq_norm,sub_sub_cancel]
  exact ha.trans_lt (half_lt_self p)

/-- The resolvent of the ordered expansion is compact for every
parameter in the resolvent set. -/
theorem compact_resolvent (S : HeatSpectrum) {z : ℂ}
    (hz : z ∈ (operator b S.level).resolventSet) :
    IsCompactOperator ((operator b S.level).resolventLM z) := by
  obtain ⟨δ,p,e⟩ := separated S (z := z) (fun i u => not_resolvent b S.level i (u ▸ hz))
  obtain ⟨_,R,r,_,c⟩ := resolvent_bound b S.level p e
  rw [r]
  refine compact_multiplier b R (fun i => (z - (S.level i : ℂ))⁻¹) c ?_
  simp only [norm_inv]
  apply Tendsto.inv_tendsto_atTop
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [(escape S).eventually (eventually_ge_atTop (z.re + a))] with i hi
  change a ≤ ‖z - (S.level i : ℂ)‖
  rw [norm_sub_rev]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re,Complex.ofReal_re]
  linarith

end KSVacuum.Physical.EnergyBasis
