import KSVacuum.WeakMaxwellInfima

/-!
# Choosing the Gaussian time and one dyadic pin ratio before all box sizes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical

open Haar.Forest.Rect.Mesh.MicroSlice

/-- Select the auxiliary time step first. For every sufficiently large
dyadic pin ratio the two conclusions hold simultaneously for all X. -/
theorem dyadic_result_of_gaussian (θ : Oscillator.Threshold)
    (build : ∀ {m : ℕ} {c r : ℝ} {hm : 1 < m}, 2*c ≤ 1 → MicroEuler.Short r →
      c < r → ∀ v : Parameters m c, GaussianLayers hm v θ) :
    ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ hm : 1 < 2^j, GapConclusion hm ∧ CommonGap hm := by
  have p : ∀ᶠ c in 𝓝[>] (0:ℝ), c < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨c,r,_,hc,q,s,_,t⟩ := dyadic_gaussian θ p
  filter_upwards [t] with j e
  refine ⟨e.1,fun hm => ?_⟩
  obtain ⟨v,a⟩ := e.2 hm
  have h := build (hm := hm) hc q s v
  apply GapConclusion.of_path
  intro X hX
  obtain ⟨γ,u,_⟩ := (a X hX).2 h
  exact ⟨γ,u⟩

/-- The oscillator threshold is chosen independently of the lattice,
the coupling and the prescribed upper endpoint X. -/
theorem dyadic_gap_of_layers
    (build : ∀ (θ : Oscillator.Threshold) {m : ℕ} {c r : ℝ} {hm : 1 < m},
      2*c ≤ 1 → MicroEuler.Short r → c < r → ∀ v : Parameters m c, GaussianLayers hm v θ) :
    ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ hm : 1 < 2^j, GapConclusion hm ∧ CommonGap hm := by
  obtain ⟨θ⟩ := Oscillator.threshold_exists
  exact dyadic_result_of_gaussian θ (build θ)

/-- A fixed exponent can be chosen beyond any prescribed lower bound.
The threshold on the exponent is independent of X. -/
theorem fixed_gap_of_layers
    (build : ∀ (θ : Oscillator.Threshold) {m : ℕ} {c r : ℝ} {hm : 1 < m},
      2*c ≤ 1 → MicroEuler.Short r → c < r → ∀ v : Parameters m c, GaussianLayers hm v θ)
    (j₀ : ℕ) :
    ∃ j : ℕ, j₀ ≤ j ∧ 36 ≤ 2^j ∧ ∃ hm : 1 < 2^j, GapConclusion hm ∧ CommonGap hm := by
  obtain ⟨j,p,b,h⟩ := ((eventually_ge_atTop j₀).and (dyadic_gap_of_layers build)).exists
  have e : 1 < 2^j := (by decide : 1 < 36).trans_le b
  exact ⟨j,p,b,e,h e⟩

end KSVacuum.Physical
