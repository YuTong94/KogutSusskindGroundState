import KSVacuum.CoverKernelRunTime

/-!
# Regular history pushforward at the canonical terminal rate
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
include d meas

theorem Canonical.pushforward :
    Measure.map ((a.run hc sf r₀ small).historyField (j+1) le_rfl)
      ((((a.run hc sf r₀ small).level 0).haar.restrict ((a.run hc sf r₀ small).passes s ρ (j+1) le_rfl)).withDensity φ) =
    ((a.run hc sf r₀ small).level (j+1)).haar.withDensity ((a.run hc sf r₀ small).historyDensity s ρ φ (j+1) le_rfl) :=
  d.actual.pushforward le_rfl meas

include start h init

/-- The density after restricting the microscopic law to full regular
histories uses one time-independent rate and one time-independent list. -/
theorem Canonical.density :
    ((a.run hc sf r₀ small).level (j+1)).Tracked ρ (s (j+1))
      (a.square.finalEntries hc sf r₀ small α A G) (a.square.perTime hc sf r₀ small α A G s R * duration j l c s)
      (4 * (H + windowCharge (standardWindows m a.m_pos) α A B β ρ) *
        ((a.run hc sf r₀ small).level (j+1)).sites * s (j+1) ^ 4)
      ((a.run hc sf r₀ small).historyDensity s ρ φ (j+1) le_rfl) := by
  have r := d.actual.restricted (a.uses hc sf r₀ small) le_rfl meas h start init
  rw [d.tensor,d.scaled start R] at r
  exact r

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
