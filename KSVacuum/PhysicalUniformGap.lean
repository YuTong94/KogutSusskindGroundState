import KSVacuum.MicroLocalCompact
import KSVacuum.PhysicalUniformBound

/-!
# The uniform finite-volume spectral gap of the gauge-invariant Kogut–Susskind Hamiltonian
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.UniformGap

open Haar.Forest.Rect.Mesh.MicroSlice

/-- Theorem 1 of `paper/UniformGap.tex`. The energy units
are g² and the dimensionless spacing is x/N. The bound covers every even
spatial count from four onward on one common positive compact interval. -/
theorem theorem_one {x₀ X : ℝ} (hx₀ : 0 < x₀) (_hX : x₀ ≤ X) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      ∀ x ∈ Set.Icc x₀ X, γ ≤ E₁ N x - E₀ N x := by
  obtain ⟨m,h,b⟩ := ((eventually_gt_atTop 1).and (uniform_pinned hx₀ X)).exists
  exact translated hx₀ (b h)

/-- In particular no lattice-dependent threshold is needed at fixed volume. -/
theorem fixed_volume {x : ℝ} (hx : 0 < x) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      γ ≤ E₁ N x - E₀ N x := by
  obtain ⟨γ,q,h⟩ := theorem_one hx le_rfl
  exact ⟨γ,q,fun N _ d e => h N d e x ⟨le_rfl,le_rfl⟩⟩

end KSVacuum.Physical.UniformGap
