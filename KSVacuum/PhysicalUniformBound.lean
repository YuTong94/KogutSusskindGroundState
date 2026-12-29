import KSVacuum.PhysicalUniformSpectrum
import KSVacuum.BoxRange

/-!
# UniformGap Theorem 1 from an estimate along the auxiliary pinning path
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion
namespace KSVacuum.Physical.UniformGap

variable {m : ℕ} {hm : 1 < m} {x₀ X : ℝ}

/-- Specialize the path estimate at zero pin strength. In the final statement
only the normalized gauge-invariant eigenvalues of equation (1) occur. -/
theorem translated (hx₀ : 0 < x₀)
    (h : ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ} (n : Size N) {x u : ℝ},
      x ∈ Set.Icc x₀ X → u ∈ Set.Icc (0:ℝ) 1 → γ ≤ gap n.pos hm x u / x) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      ∀ x ∈ Set.Icc x₀ X, γ ≤ E₁ N x - E₀ N x := by
  obtain ⟨γ,hγ,b⟩ := h
  refine ⟨γ,hγ,?_⟩
  intro N _ f e x hx
  rw [difference (by omega : 2 ≤ N) hm (hx₀.trans_le hx.1)]
  exact b ⟨e,f⟩ hx ⟨le_refl 0,zero_le_one⟩

end KSVacuum.Physical.UniformGap
