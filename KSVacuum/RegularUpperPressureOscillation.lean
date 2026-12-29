import KSVacuum.RegularUpperPressureBand

/-!
# Oscillation at compact and shrinking physical lengths
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open MicroSlice
open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open scoped ENNReal
variable {N q l m n j i : ℕ}
namespace RunPlan
variable {N' q' l' : ℕ} (a : RunPlan N q l m n j) (b : RunPlan N' q' l' m n j)
variable [NeZero N] [NeZero N'] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {G : Entries} {α A ρ ρ' ξ : ℝ}

variable {W : Finset (Σ k : ℕ, Window k)} {H R : ℝ}
  (x : N = q*m^j*n) (y : N' = q'*m^j*n)
  (u : (a.run hc sf r₀ small).UniformInputs W α A ρ H R G (spacing m n ξ))
  (v : (b.run hc sf r₀ small).UniformInputs W α A ρ H R G (spacing m n ξ))
  (d : PlaneTransfers ξ c)
include x y u v d

/-- Only the two *uniform* rounding plans are used to bound the
pressure difference between arbitrary rectangles in the range. -/
theorem oscillation :
    (periodBand N N' l l' m n j).Oscillates ξ c
      (2 * pressureRadius (pressureBudget W α A B β ρ H) c (spacing m n ξ (j+1))) := by
  intro X Y T X' Y' T' _ _ _ _ _ _ g h
  have p : Decreasing ξ c := d.decreasing u.moments.initial hc u.step
  have r := a.period_bracket b hc sf r₀ small x y p g
  have s := a.period_bracket b hc sf r₀ small x y p h
  have e := (abs_le.mp (a.rounded_consistency b hc sf r₀ small x y u v)).2
  rw [abs_le]
  constructor <;> linarith only [r.1,r.2,s.1,s.2,e]

theorem compact_oscillation {z : ℝ} (w : 0 < z) (g : z/m ≤ spacing m n ξ (j+1)) :
    (periodBand N N' l l' m n j).Oscillates ξ c
      (2 * compactPrice (pressureBudget W α A B β ρ H) c m z) := by
  have e : 0 < (m:ℝ) := by exact_mod_cast a.m_pos
  intro _ _ _ _ _ _ _ _ _ _ _ _ r s
  exact (a.oscillation b hc sf r₀ small x y u v d r s).trans
    (mul_le_mul_of_nonneg_left (pressure_compact pressureBudget_pos.le hc e w g) (by norm_num))

theorem shrinking_oscillation {z : ℝ} (w : 0 < z) (h : 1 ≤ Weak.R z)
    (g : z/Weak.R z^2/m ≤ spacing m n ξ (j+1)) :
    (periodBand N N' l l' m n j).Oscillates ξ c
      (2 * (shrinkingPrice (pressureBudget W α A B β ρ H) c m * Weak.R z^7 / z^3)) := by
  have e : 0 < (m:ℝ) := by exact_mod_cast a.m_pos
  intro _ _ _ _ _ _ _ _ _ _ _ _ r s
  exact (a.oscillation b hc sf r₀ small x y u v d r s).trans
    (mul_le_mul_of_nonneg_left (pressure_shrinking pressureBudget_pos.le hc e w h g) (by norm_num))

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
