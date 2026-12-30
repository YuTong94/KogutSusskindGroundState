import KSVacuum.PhysicalGaussianEndpoint

/-!
# Both physical spectral gaps in Theorem 1 of KS_vacuum

The Hamiltonian is equation (1) in inverse side-length units. The two
levels are counted with multiplicity on the gauge-invariant subspace.
The pin uses the smoothed spatial winding construction in `FixedBox.family`.
The proof fixes the subdivision ratio before the choice of the upper
endpoint. The circuit complexity assertion is outside these results.
-/

noncomputable section
open Filter Topology
namespace KSVacuum.Physical.FixedBox

/-- The two positive infima in the manuscript. The lower cutoff on
the dyadic exponent is independent of the final size X. -/
theorem theorem_one_infima :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ hm : 1 < 2^j, 36 ≤ 2^j ∧
      ∀ X : ℝ, 0 < X → 0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) := by
  obtain ⟨j₀,h⟩ := eventually_atTop.mp dyadic_gap
  refine ⟨j₀,fun j hj => ?_⟩
  obtain ⟨q,d⟩ := h j hj
  have hm : 1 < 2^j := (by decide : 1 < 36).trans_le q
  exact ⟨hm,q,(d hm).1⟩

/-- One strictly positive lower bound on both legs of the preparation
path. The first leg extends to every strictly positive coupling below X.
There is no minimum coupling depending on the lattice size. -/
theorem theorem_one :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ hm : 1 < 2^j, 36 ≤ 2^j ∧
      ∀ X : ℝ, 0 < X → ∃ γ : ℝ, 0 < γ ∧
        ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
          (∀ x ∈ Set.Ioc (0:ℝ) X, γ ≤ E₁ hm N x 1 - E₀ hm N x 1) ∧
          (∀ u ∈ Set.Icc (0:ℝ) 1, γ ≤ E₁ hm N X u - E₀ hm N X u) := by
  obtain ⟨j₀,h⟩ := eventually_atTop.mp dyadic_gap
  refine ⟨j₀,fun j hj => ?_⟩
  obtain ⟨q,d⟩ := h j hj
  have hm : 1 < 2^j := (by decide : 1 < 36).trans_le q
  exact ⟨hm,q,(d hm).2⟩

end KSVacuum.Physical.FixedBox
