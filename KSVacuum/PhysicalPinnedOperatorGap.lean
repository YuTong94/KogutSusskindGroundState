import KSVacuum.PhysicalPinnedSimple
import KSVacuum.PhysicalPinnedCompact
import KSVacuum.PhysicalPinnedRealization
import KSVacuum.PhysicalPinnedDistance

/-!
# Operator formulation of a positive physical gap
-/

noncomputable section
open Filter Topology
open scoped InnerProductSpace LinearPMap
namespace KSVacuum.Physical.FixedBox

open UniformGap (Domain Space includeState)
open scoped Resolution
variable {m N : ℕ} [NeZero N] {x u γ : ℝ} {hm : 1 < m}

/-- A densely defined self-adjoint operator singled out by the physical
form and its Peter–Weyl action, compact resolvent, a simple lowest energy and a
quantitative resolvent estimate up to distance `γ` from the ground energy.
The resolvent uses the convention `(z - H)⁻¹`. -/
def OperatorGap (hm : 1 < m) (N : ℕ) [NeZero N] (x u γ : ℝ) : Prop :=
  ∃ H : Space N →ₗ.[ℂ] Space N, Dense (H.domain : Set (Space N)) ∧ IsSelfAdjoint H ∧
    H.IsClosed ∧ (∀ z ∈ H.resolventSet, IsCompactOperator (H.resolventLM z)) ∧
    Casimir.Realization hm x u H ∧
    (∀ v y : Space N, (v,y) ∈ H.graph ↔ ∃ w : Domain N, includeState w = v ∧
      ∀ a : Domain N, pair hm x u a w = ⟪includeState a,y⟫_ℂ) ∧
    ∃ (S : HeatSpectrum) (b : HilbertBasis ℕ ℂ (Space N)),
      (∀ i, (b i,(S.level i : ℂ) • b i) ∈ H.graph) ∧
      H.resolventSetᶜ = Set.range (fun i => (S.level i : ℂ)) ∧
      E₀ hm N x u = S.level 0 ∧ E₁ hm N x u = S.level 1 ∧
      0 < γ ∧ γ ≤ E₁ hm N x u - E₀ hm N x u ∧
      (IsLeast {t : ℝ | (t:ℂ) ∉ H.resolventSet} (E₀ hm N x u) ∧
        IsLeast {t : ℝ | (t:ℂ) ∉ H.resolventSet ∧ t ≠ E₀ hm N x u} (E₁ hm N x u)) ∧
      Metric.infDist (E₀ hm N x u : ℂ) (H.resolventSetᶜ \ {(E₀ hm N x u : ℂ)}) =
        E₁ hm N x u - E₀ hm N x u ∧
      (∀ v, (v,(E₀ hm N x u : ℂ) • v) ∈ H.graph ↔ ∃ c : ℂ, v = c • b 0) ∧
      ∀ z : ℂ, 0 < ‖z - (E₀ hm N x u : ℂ)‖ → ‖z - (E₀ hm N x u : ℂ)‖ < γ →
        z ∈ H.resolventSet ∧
        ∃ R : Space N →L[ℂ] Space N, H.resolventLM z = R.toLinearMap ∧
          ‖R‖ ≤ (min ‖z - (E₀ hm N x u : ℂ)‖ (γ - ‖z - (E₀ hm N x u : ℂ)‖))⁻¹

theorem operator_gap (hN : 4 ≤ N) (hx : 0 < x) (hu : 0 ≤ u) (p : 0 < γ)
    (gap : γ ≤ E₁ hm N x u - E₀ hm N x u) : OperatorGap hm N x u γ := by
  obtain ⟨d⟩ := resolution hm (show 2 ≤ N by omega) hx hu
  have g := sub_pos.mp (p.trans_le gap)
  exact ⟨d.hamiltonian,d.dense,d.selfAdjoint,d.closed,
    fun _ hz => EnergyBasis.compact_resolvent d.basis d.S hz,Casimir.realization d hx,
    d.graph_iff hx,d.S,d.basis,d.eigenmode,
    d.spectrum,d.lowest.1,d.lowest.2,p,gap,d.least_levels g,d.spectral_distance g,
    d.simple g,d.isolation gap⟩

end KSVacuum.Physical.FixedBox
