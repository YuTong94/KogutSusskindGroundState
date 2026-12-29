import KSVacuum.CoverKernelRunActual
import KSVacuum.RegularUpperCompactFaces

/-!
# Every retained level has exactly the terminal physical volume
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RunPlan

variable {N q l m n j i : ℕ} [NeZero N] {c B β : ℝ}
  (a : RunPlan N q l m n j)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "T₀" => a.run hc sf r₀ small

theorem retained_volume (z : ℝ) (hi : i ≤ j) :
    ((T₀).level (i+1)).sites * spacing m n z (i+1) ^ 3 =
    ((T₀).level (j+1)).sites * spacing m n z (j+1) ^ 3 := by
  have u := a.retained_counts hc sf r₀ small i
  have v := a.retained_counts hc sf r₀ small j
  have k : (m:ℝ)^(j-i) * (m:ℝ)^i = (m:ℝ)^j := by
    rw [← pow_add,Nat.sub_add_cancel hi]
  rw [GridLevel.site_count,GridLevel.site_count,u.1,u.2.1,u.2.2.1,v.1,v.2.1,v.2.2.1,
    Nat.sub_self,pow_zero,mul_one,mul_one,spacing,spacing]
  simp only [Nat.cast_mul,Nat.cast_pow,← k]
  ring

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
