import KSVacuum.CoverKernelRunLists

/-!
# Linearity of the entire scalar through any retained level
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
variable {l' : ℕ} (a : RunPlan N q l m n j) (b : RunPlan N q l' m n j)
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {G : Entries} {α A z : ℝ}

def ticks (m n j : ℕ) : ℕ → ℕ
  | 0 => n*m^j
  | i+1 => m^(j-i)

theorem time_count (i : ℕ) : ((a.run hc sf r₀ small).level i).T = l * ticks m n j i := by
  cases i with
  | zero => exact mul_assoc _ _ _
  | succ i => rfl

theorem time_scale (i : ℕ) :
    (((a.run hc sf r₀ small).level i).T:ℝ) / l = (ticks m n j i:ℝ) := by
  rw [a.time_count,Nat.cast_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr a.l_pos.ne')]

variable {k : ℕ} (h : k ≤ j+1) (v : ∀ i < k, (a.run hc sf r₀ small).Valid G α A i)
  (p : 0 < α) (sz : (a.run hc sf r₀ small).Fits α A k) (sz' : (b.run hc sf r₀ small).Fits α A k)
include h v p sz sz'

variable {s : ℕ → ℝ} (range_s : ∀ i < k, 0 < s i ∧ s i ≤ 1)
include range_s

/-- A microscopic scalar per initial slice and all subsequent scalar
corrections together have the same quotient by the temporal count at
any chosen level on the two runs. -/
theorem same_rate (R : ℝ) (i : ℕ) :
    (R * ((a.run hc sf r₀ small).level 0).T + ∑ t ∈ range k, (a.run hc sf r₀ small).scalars α A G s t) /
      ((a.run hc sf r₀ small).level i).T =
    (R * ((b.run hc sf r₀ small).level 0).T + ∑ t ∈ range k, (b.run hc sf r₀ small).scalars α A G s t) /
      ((b.run hc sf r₀ small).level i).T := by
  rw [a.time_count hc sf r₀ small i,b.time_count hc sf r₀ small i,
    Nat.cast_mul,Nat.cast_mul,← div_div,← div_div]
  apply congrArg (fun x : ℝ => x / (ticks m n j i:ℝ))
  rw [add_div,add_div,mul_div_assoc,mul_div_assoc,a.time_scale,b.time_scale,
    a.same_total b hc sf r₀ small h v p sz sz' range_s]

/-- Exact proportionality to the time count at the end of a prefix. -/
theorem total_linear (R : ℝ) :
    R * ((b.run hc sf r₀ small).level 0).T + ∑ t ∈ range k, (b.run hc sf r₀ small).scalars α A G s t =
    ((R * ((a.run hc sf r₀ small).level 0).T + ∑ t ∈ range k, (a.run hc sf r₀ small).scalars α A G s t) /
      ((a.run hc sf r₀ small).level k).T) * ((b.run hc sf r₀ small).level k).T :=
  (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne _))).mp
    (a.same_rate b hc sf r₀ small h v p sz sz' range_s R k).symm

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
