import KSVacuum.WeakMaxwellFamily
import KSVacuum.PhysicalGaussianDyadic

/-!
# One positive gap for both legs of the fixed-box path
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical

open Haar.Forest.Rect.Mesh.MicroSlice
variable {m N : ℕ} [NeZero N] {x X u c : ℝ}
variable {hm : 1 < m} {θ : Oscillator.Threshold}

/-- The two spectral assertions of Theorem 1 of KS_vacuum.
The pin ratio is fixed before the final side length. -/
def GapConclusion (hm : 1 < m) : Prop :=
  ∀ X : ℝ, 0 < X → 0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X)

/-- A single positive bound for every lattice on both legs, expressed
using the levels of the physical Hamiltonian with the specified pin. -/
def CommonGap (hm : 1 < m) : Prop :=
  ∀ X : ℝ, 0 < X → ∃ γ : ℝ, 0 < γ ∧
    ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      (∀ x ∈ Set.Ioc (0:ℝ) X, γ ≤ FixedBox.E₁ hm N x 1 - FixedBox.E₀ hm N x 1) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, γ ≤ FixedBox.E₁ hm N X u - FixedBox.E₀ hm N X u)

theorem PathBound.fixed {γ : ℝ} (h : PathBound hm X γ) (n : Size N) :
    (∀ x ∈ Set.Ioc (0:ℝ) X, γ ≤ FixedBox.E₁ hm N x 1 - FixedBox.E₀ hm N x 1) ∧
    (∀ u ∈ Set.Icc (0:ℝ) 1, γ ≤ FixedBox.E₁ hm N X u - FixedBox.E₀ hm N X u) := by
  simp only [FixedBox.difference]
  exact ⟨fun _ q => h.first n q.1 q.2,fun _ q => h.second n q.1 q.2⟩

theorem GapConclusion.of_path (h : ∀ X : ℝ, 0 < X → ∃ γ, PathBound hm X γ) :
    GapConclusion hm ∧ CommonGap hm := by
  constructor
  · intro X hX
    obtain ⟨γ,d⟩ := h X hX
    obtain ⟨w,t⟩ := d.infima hX
    exact ⟨d.positive.trans_le w,d.positive.trans_le t⟩
  intro X hX
  obtain ⟨γ,d⟩ := h X hX
  exact ⟨γ,d.positive,fun N _ f e => d.fixed ⟨e,f⟩⟩

theorem GaussianLayers.fixed_ratio {v : Parameters m c}
    (h : GaussianLayers hm v θ) (hc : 2*c ≤ 1) :
    GapConclusion hm ∧ CommonGap hm := by
  apply GapConclusion.of_path
  intro X hX
  obtain ⟨γ,b,_⟩ := path_of_gaussian h hc hX
  exact ⟨γ,b⟩

end KSVacuum.Physical
