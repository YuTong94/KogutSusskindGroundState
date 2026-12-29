import KSVacuum.CoverKernelRunActual

/-!
# Stopping the manuscript plan at any retained scale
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

include a in
/-- Stop after the irregular subdivision and `i` further reductions.
The temporal endpoint can be chosen directly, independently of the
unused steps of the spatial plan. -/
theorem subplan {r : ℕ} (h : i ≤ j) (p : 0 < r) (e : 2 ∣ r) :
    RunPlan N (q*m^(j-i)) r m n i := by
  refine ⟨a.spatial_pos _,p,dvd_mul_of_dvd_left a.spatial _,e,a.large,a.lower,a.upper,?_⟩
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel h,a.pitch]

theorem manuscript_prefix (hm : 100 ≤ m) (room : 32*m ≤ N) (p : 0 < l)
    (e : 2 ∣ l) (h : i ≤ Plan.levels m N) :
    RunPlan N (32*m^(Plan.levels m N-i)) l m (N/(32*m^Plan.levels m N)) i :=
  (manuscript hm room p e).subplan h p e

theorem manuscript_count (m N i : ℕ) :
    32 ∣ 32*m^(Plan.levels m N-i) := dvd_mul_right _ _

variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

theorem terminal_counts :
    let U := (a.run hc sf r₀ small).level (j+1)
    U.N = q ∧ U.M = q ∧ U.T = l ∧ U.d = m^j*n := by
  simpa only [min_self,Nat.sub_self,pow_zero,mul_one] using a.retained_counts hc sf r₀ small j

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
