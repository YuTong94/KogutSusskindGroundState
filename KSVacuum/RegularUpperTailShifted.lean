import KSVacuum.RegularUpperTailPressure
import KSVacuum.RegularUpperTailQuarter
import KSVacuum.RegularUpperTailGap

/-!
# An exceptional earlier face pays for changing periods and losing eight tiles
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

variable {δ κ P V₀ : ℝ} {D₀ : ℕ → ℝ}

namespace GridRun
variable (t : GridRun X Y c B β n)
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν]
  {D : Set (t.level 0).Links}

variable (s : t.Spacings z) (p : 0 < z 0)
include s p

variable (k : 0 < δ) (v : 0 ≤ V₀) (e : UnequalCut δ V₀ E (z n))
include k v e

theorem shifted_exception (a : j + 200 ≤ n) (q : Scales.tail (δ/2) (z n) ≤ P)
    (u : D₀ j ≤ Scales.tail (δ/2) (z j)) :
    exp E * D₀ j ≤ P^8 * Scales.tail (δ/2/2/2) (z j) := by
  have b : j ≤ n := by omega
  have h := e.smaller k v (t.positive s p b) (t.growing s p b le_rfl)
  have d := u.trans (t.exception_cost s p le_rfl a (half_pos k) q)
  refine (mul_le_mul_of_nonneg_left d (exp_pos E).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (absorb_pressure h.2.2) (by positivity)

theorem shifted_quarter {J : ℕ}
    (late : r < n) (g : 200 ≤ r) (vol : (t.level n).sites * z n ^ 3 ≤ V₀)
    (c : 8 ≤ J) (q : Scales.tail (δ/2) (z n) ≤ P)
    (ih : ∀ j < n, D₀ j ≤ Scales.tail (δ/2) (z j)) :
    ∑ j ∈ Finset.range (n-r+1), 9 * (t.level j).sites * (P ^ (J-8) * (exp E * D₀ j)) ≤
      P ^ J * (1/4) := by
  have y : 0 < P := (exp_pos _).trans_le q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (t.sum_quarter s p (Nat.sub_le n r) (half_pos k) vol e.2.1) (pow_nonneg y.le J))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have d := t.shifted_exception s p k v e (by omega : j + 200 ≤ n) q (ih j (by omega))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d
    (pow_nonneg y.le (J-8))) (mul_nonneg (by norm_num) (t.level j).sites_nonneg)).trans_eq ?_
  rw [← mul_assoc (P ^ (J-8)),← pow_add,Nat.sub_add_cancel c]
  ring

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
