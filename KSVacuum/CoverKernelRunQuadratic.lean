import KSVacuum.CoverKernelRunDensity

/-!
# Leading assigned quadratic approximation on the regular set
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N q l m n j i : ℕ}
open MeasureTheory
open scoped ENNReal

namespace RunPlan
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {G : Entries} {α A ρ : ℝ} {s : ℕ → ℝ}

variable {hc sf r₀ small}
variable {a : RunPlan N q l m n j} (d : a.Canonical hc sf r₀ small α A ρ G s)
  {φ : ((a.run hc sf r₀ small).level 0).Links → ℝ≥0∞} (meas : Measurable φ)
  {R H : ℝ} (start : 0 < s 0) (h : 0 ≤ H)
  (init : ∀ x ∈ ((a.run hc sf r₀ small).level 0).good ρ (s 0), φ x ≠ ⊤ ∧ 0 < (φ x).toReal ∧
    |log (φ x).toReal - (R * duration j l c s - ((a.run hc sf r₀ small).level 0).energy G (s 0) x)| ≤
      H * ((a.run hc sf r₀ small).level 0).sites * s 0 ^ 4)


omit [NeZero N] in
private theorem group_error {P V X E t : ℝ} (p : 0 < t) (u : t ≤ 1) (v : 0 ≤ V)
    (x : 0 ≤ X) (r : P ≤ X * V * t^4 + E * V * t^((47:ℝ)/100)) :
    P ≤ (X+E) * V * t^((47:ℝ)/100) := by
  have w : t^4 ≤ t^((47:ℝ)/100) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge p u (by norm_num)
  rw [add_mul,add_mul]
  exact r.trans (add_le_add (mul_le_mul_of_nonneg_left w (mul_nonneg x v)) le_rfl)

include d meas start h init

/-- The leading assigned quadratic approximates the logarithm with an
explicit single constant multiplying the retained volume and 47/100
power of the terminal spacing. -/
theorem Canonical.quadratic (p : 0 < α) (u : s (j+1) ≤ 1)
    {x : ((a.run hc sf r₀ small).level (j+1)).Links}
    (good : x ∈ ((a.run hc sf r₀ small).level (j+1)).good ρ (s (j+1))) :
    |log (((a.run hc sf r₀ small).historyDensity s ρ φ (j+1) le_rfl) x).toReal -
      ((a.square.perTime hc sf r₀ small α A G s R * duration j l c s) -
        (s (j+1))⁻¹ * classicalPart ((a.run hc sf r₀ small).level (j+1)).D x)| ≤
    (4 * (H + windowCharge (standardWindows m a.m_pos) α A B β ρ) + terminalPrice α A ρ) *
      ((a.run hc sf r₀ small).level (j+1)).sites * s (j+1)^((47:ℝ)/100) := by
  have e := (a.run hc sf r₀ small).positive d.actual.steps.spacing start le_rfl
  have g := (d.actual.valid _ le_rfl).2
  rw [d.tensor] at g
  have r := (d.density meas start h init).terminal good p e u g
  exact group_error e u (GridLevel.sites_pos _).le
    (mul_nonneg (by norm_num) (add_nonneg h windowCharge_nonneg)) r

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
