import KSVacuum.CoverKernelRunActual
import KSVacuum.RootedJetGridCounts

/-!
# Exact site counts at every retained scale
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
variable (a : RunPlan N q l m n j)
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

theorem retained_sites (i : ℕ) :
    ((a.run hc sf r₀ small).level (i+1)).sites = (q:ℝ)*q*l*((m:ℝ)^(j-i))^3 := by
  have d := a.retained_counts hc sf r₀ small i
  rw [GridLevel.site_count,d.1,d.2.1,d.2.2.1]
  push_cast
  ring

theorem uniform_sites (x : N = q*m^j*n) :
    ((a.run hc sf r₀ small).level 0).sites = (q:ℝ)*q*l*((n:ℝ)*m^j)^3 := by
  have d := a.initial_counts hc sf r₀ small
  rw [GridLevel.site_count,d.1,d.2.1,d.2.2.1,x]
  push_cast
  ring

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
