import KSVacuum.CoverKernelRunTime

/-!
# Physical volume and the scalar per volume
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
include d

theorem Canonical.volume :
    (N*s 0)^2 * duration j l c s = ((a.run hc sf r₀ small).level 0).sites * (c*s 0^3) := by
  rw [d.duration_start,GridLevel.site_count]
  change (N*s 0)^2 * (c*s 0*((a.run hc sf r₀ small).level 0).T) =
    ((N:ℝ)*N*((a.run hc sf r₀ small).level 0).T)*(c*s 0^3)
  ring

/-- Scalar per physical volume when the microscopic exponent contributes
`R` per physical volume. -/
theorem Canonical.volume_eval (start : 0 < s 0) (R : ℝ) :
    a.square.perTime hc sf r₀ small α A G s (R * (N*s 0)^2) * duration j l c s /
      ((N*s 0)^2 * duration j l c s) =
    R + ((∑ i ∈ range (j+1), (a.run hc sf r₀ small).scalars α A G s i) /
      ((a.run hc sf r₀ small).level 0).sites) / (c*s 0^3) := by
  have z := mul_pos ((a.run hc sf r₀ small).level 0).sites_pos (mul_pos hc (pow_pos start 3))
  rw [← d.scaled start _,mul_assoc R,d.volume,add_div,mul_div_cancel_right₀ _ z.ne',div_div]

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
