import KSVacuum.RegularUpperTailQuarter
import KSVacuum.RegularUpperTailGap

/-!
# Absorbing the sum over all earlier exceptional blocks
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

theorem exception_quarter {J : ℕ}
    (b : i ≤ n) (late : r < i) (g : 200 ≤ r) (k : 0 < δ)
    (vol : (t.level n).sites * z n ^ 3 ≤ V₀)
    (e : faceLossPrice (δ/2/2) * V₀ * z n ≤ 1/4)
    (c : 8 ≤ J) (q : Scales.tail (δ/2) (z i) ≤ P)
    (ih : ∀ j < i, D₀ j ≤ Scales.tail (δ/2) (z j)) :
    ∑ j ∈ Finset.range (i-r+1), 9 * (t.level j).sites * (P ^ (J-8) * D₀ j) ≤
      P ^ J * (1/4) := by
  have v : 0 < P := (exp_pos _).trans_le q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (t.sum_quarter s p ((Nat.sub_le i r).trans b) k vol e) (pow_nonneg v.le J))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have d := (ih j (by omega)).trans (t.exception_cost s p b
    (by omega : j + 200 ≤ i) (half_pos k) q)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d
    (pow_nonneg v.le (J-8))) (mul_nonneg (by norm_num) (t.level j).sites_nonneg)).trans_eq ?_
  rw [← mul_assoc (P ^ (J-8)),← pow_add,Nat.sub_add_cancel c]
  ring

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
