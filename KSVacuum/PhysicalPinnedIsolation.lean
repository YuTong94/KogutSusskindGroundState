import KSVacuum.PhysicalPinnedGraph
import KSVacuum.PhysicalPinnedSpectrum

/-!
# Isolation of the pinned ground energy in the complex spectrum
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.FixedBox.Resolution

open UniformGap (Domain Space includeState)
variable {m N : ℕ} [NeZero N] {x u : ℝ} {hm : 1 < m} (d : Resolution hm N x u)

theorem spectrum : d.hamiltonian.resolventSetᶜ =
    Set.range (fun i => (d.S.level i : ℂ)) := EnergyBasis.spectrum _ _

theorem first_gap {γ : ℝ} (gap : γ ≤ E₁ hm N x u - E₀ hm N x u)
    {i : ℕ} (hi : i ≠ 0) : γ ≤ d.S.level i - d.S.level 0 := by
  rw [d.lowest.1,d.lowest.2] at gap
  exact gap.trans (sub_le_sub (d.S.ordered (show 1 ≤ i by omega)) le_rfl)

/-- A punctured complex disk about the first level is contained in the
resolvent set. The inverse is uniformly bounded away from both rims. -/
theorem isolation {γ : ℝ} (gap : γ ≤ E₁ hm N x u - E₀ hm N x u)
    (z : ℂ) (p : 0 < ‖z - (E₀ hm N x u : ℂ)‖) (q : ‖z - (E₀ hm N x u : ℂ)‖ < γ) :
    z ∈ d.hamiltonian.resolventSet ∧
    ∃ R : Space N →L[ℂ] Space N, d.hamiltonian.resolventLM z = R.toLinearMap ∧
      ‖R‖ ≤ (min ‖z - (E₀ hm N x u : ℂ)‖ (γ - ‖z - (E₀ hm N x u : ℂ)‖))⁻¹ := by
  rw [d.lowest.1] at p q ⊢
  have h (i : ℕ) : min ‖z - (d.S.level 0 : ℂ)‖ (γ - ‖z - (d.S.level 0 : ℂ)‖) ≤
      ‖z - (d.S.level i : ℂ)‖ := by
    by_cases hi : i = 0
    · rw [hi]
      exact min_le_left _ _
    apply (min_le_right _ _).trans
    have e := d.first_gap gap hi
    have a := dist_triangle (d.S.level i : ℂ) z (d.S.level 0 : ℂ)
    simp only [dist_eq_norm] at a
    rw [norm_sub_rev _ z] at a
    have k := Complex.re_le_norm ((d.S.level i : ℂ) - (d.S.level 0 : ℂ))
    rw [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at k
    exact sub_le_iff_le_add.mpr ((e.trans k).trans a)
  obtain ⟨a,R,b,c,_⟩ := EnergyBasis.resolvent_bound d.basis d.S.level
    (lt_min p (sub_pos.mpr q)) h
  exact ⟨a,R,b,c⟩

end KSVacuum.Physical.FixedBox.Resolution
