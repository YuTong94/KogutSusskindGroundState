import KSVacuum.PhysicalPinnedInverse
import KSVacuum.HeatTrace

/-!
# No further spectrum for a trace-class heat expansion
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.EnergyBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ℕ ℂ E) (levels : ℕ → ℝ)

theorem escape (S : HeatSpectrum) : Tendsto S.level atTop atTop := by
  apply tendsto_atTop.2
  intro r
  have h := (S.heat 1 one_pos).tendsto_atTop_zero
  filter_upwards [h.eventually (gt_mem_nhds (Real.exp_pos (-r)))] with i hi
  change Real.exp (-1 * S.level i) < Real.exp (-r) at hi
  rw [Real.exp_lt_exp,neg_one_mul,neg_lt_neg_iff] at hi
  exact hi.le

theorem separated (S : HeatSpectrum) {z : ℂ} (h : ∀ i, z ≠ (S.level i : ℂ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ ‖z - (S.level i : ℂ)‖ := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((escape S).eventually (eventually_ge_atTop (z.re+1)))
  obtain ⟨j,_,hj⟩ := (range (k+1)).exists_min_image (fun i => ‖z - (S.level i : ℂ)‖)
    (by simp)
  refine ⟨min 1 ‖z - (S.level j : ℂ)‖,lt_min one_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (h j))),?_⟩
  intro i
  rcases le_or_gt k i with a|a
  · apply (min_le_left _ _).trans
    rw [norm_sub_rev]
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re,Complex.ofReal_re]
    linarith [hk i a]
  exact (min_le_right _ _).trans (hj i (mem_range.mpr (by omega)))

/-- The complement of Mathlib's resolvent set is exactly the range
of the ordered physical energy levels. -/
theorem spectrum (S : HeatSpectrum) :
    (operator b S.level).resolventSetᶜ = Set.range (fun i => (S.level i : ℂ)) := by
  ext z
  constructor
  · intro h
    by_contra g
    obtain ⟨δ,p,e⟩ := separated S (z := z) (fun i u => g ⟨i,u.symm⟩)
    exact h (resolvent_bound b S.level p e).1
  rintro ⟨i,rfl⟩
  exact not_resolvent b S.level i

end KSVacuum.Physical.EnergyBasis
