import KSVacuum.CoverKernelFineProvided

/-!
# A lattice-independent regular input for every sufficiently large block ratio
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal

open ScheduledRun PW.Micro PW.Micro.Barrier Mesh.MicroSlice

variable {m : ℕ} {r c B β R δ μ E ν D S W C : ℝ} {K : ℕ → ℕ → ℝ}
variable (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
  (w : MicroEuler.Slab r S c) (t : TimeWindow c W S physicalDrift)
  (e : 0 ≤ C) (coeff : UniformCoefficients r c S C) (h : RootBounds r c R δ μ E ν D K)
include hc sf r₀ small w t e coeff h
open Filter

theorem pairs_for_large_ratios :
    ∀ᶠ m : ℕ in atTop, ∀ (hm : 1 < m) (θ : Oscillator.Threshold) (d : ℕ) (Z : ℝ),
      ∃ (p : Weak.Constants m θ c) (J : ℝ), d ≤ p.chart.k ∧ Z ≤ p.chart.C ∧
        Microscopic.PairedInput hm p J := by
  filter_upwards [standard_ratios r₀, eventually_ge_atTop 100] with m v large
  intro hm
  exact provided hc sf r₀ small w t e coeff h hm large (v (Nat.zero_lt_of_lt hm))

/-- In particular the outer ratio may be chosen dyadic. -/
theorem dyadic_pairs :
    ∀ᶠ j : ℕ in atTop, ∀ (hm : 1 < 2^j) (θ : Oscillator.Threshold) (d : ℕ) (Z : ℝ),
      ∃ (p : Weak.Constants (2^j) θ c) (J : ℝ), d ≤ p.chart.k ∧ Z ≤ p.chart.C ∧
        Microscopic.PairedInput hm p J := by
  obtain ⟨k,f⟩ := eventually_atTop.mp (pairs_for_large_ratios hc sf r₀ small w t e coeff h)
  filter_upwards [eventually_ge_atTop k] with j u
  exact f _ (u.trans (Nat.lt_two_pow_self (n := j)).le)

end KSVacuum.Haar.Forest.Rect.Slices
