import KSVacuum.CoverKernelRunVolume
import KSVacuum.CoverKernelRunBoxSum

/-!
# A common scalar per physical volume for all periods on straight grids
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N q l m n j i : ℕ}

namespace RunPlan
variable {N' q' l' : ℕ} (a : RunPlan N q l m n j) (b : RunPlan N' q' l' m n j)
variable [NeZero N] [NeZero N'] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {G : Entries} {α A ρ ρ' : ℝ} {s : ℕ → ℝ}

/-- On all-uniform grids the total scalar divided by physical volume
is independent of both spatial and temporal count, and also of the
regularity multiplier. The microscopic scalar is specified per volume. -/
theorem uniform_volume (x : N = q*m^j*n) (y : N' = q'*m^j*n)
    (u : a.Canonical hc sf r₀ small α A ρ G s)
    (v : b.Canonical hc sf r₀ small α A ρ' G s)
    (p : 0 < α) (start : 0 < s 0) (stop : s (j+1) ≤ 1) (R : ℝ) :
    a.square.perTime hc sf r₀ small α A G s (R * (N*s 0)^2) * duration j l c s /
      ((N*s 0)^2 * duration j l c s) =
    b.square.perTime hc sf r₀ small α A G s (R * (N'*s 0)^2) * duration j l' c s /
      ((N'*s 0)^2 * duration j l' c s) := by
  rw [u.volume_eval start R,v.volume_eval start R,
    a.uniform_sum b hc sf r₀ small u.actual v.actual p start stop x y le_rfl]

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
