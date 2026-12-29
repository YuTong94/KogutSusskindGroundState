import KSVacuum.RegularUpperPressureKernel
import KSVacuum.RegularUpperPressureVolume

/-!
# Physical pressure on a uniformly rounded box
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

def pressureRadius (K c z : ℝ) := K/c * log (2/z) / z^3

theorem pressure_normalize {N V c z Z R K : ℝ} (p : 0 < N) (hc : 0 < c) (s : 0 < z)
    (vol : V = N * (c*z^3)) (h : |log Z - R| ≤ K * N * log (2/z)) :
    |log Z/V - R/V| ≤ pressureRadius K c z := by
  rw [← sub_div,abs_div,vol,abs_of_pos (by positivity : 0 < N * (c*z^3))]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq (by
    unfold pressureRadius
    field_simp)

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

def boxPressure (ξ : ℝ) :=
  log (((a.run hc sf r₀ small).level 0).kernelMass ξ) / boxVolume q l c (spacing m n ξ (j+1))

theorem rounded_pressure
    (u : (a.run hc sf r₀ small).UniformInputs W α A ρ H R G (spacing m n ξ)) :
    |a.boxPressure hc sf r₀ small ξ - a.boxCenter hc sf r₀ small α A G ξ R| ≤
      pressureRadius (pressureBudget W α A B β ρ H) c (spacing m n ξ (j+1)) := by
  have z := (a.run hc sf r₀ small).positive u.moments.iterates.steps.spacing
    u.moments.initial (le_refl (j+1))
  exact pressure_normalize ((a.run hc sf r₀ small).level (j+1)).sites_pos hc z
    (a.terminal_volume hc sf r₀ small _) u.partition

theorem rounded_consistency (x : N = q*m^j*n) (y : N' = q'*m^j*n)
    (u : (a.run hc sf r₀ small).UniformInputs W α A ρ H R G (spacing m n ξ))
    (v : (b.run hc sf r₀ small).UniformInputs W α A ρ H R G (spacing m n ξ)) :
    |a.boxPressure hc sf r₀ small ξ - b.boxPressure hc sf r₀ small ξ| ≤
      2 * pressureRadius (pressureBudget W α A B β ρ H) c (spacing m n ξ (j+1)) := by
  have h := a.rounded_pressure hc sf r₀ small u
  rw [a.common_center b hc sf r₀ small x y u.moments v.moments R,abs_le] at h
  have g := abs_le.mp (b.rounded_pressure hc sf r₀ small v)
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
