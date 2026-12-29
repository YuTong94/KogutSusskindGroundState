import KSVacuum.RegularUpperFaces
import KSVacuum.SpatialTail

/-!
# Uniform summation of weighted failure estimates down a list of levels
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

def faceLossPrice (κ : ℝ) := 72 * Scales.constant κ 4

theorem faceLossPrice_pos (k : 0 < κ) : 0 < faceLossPrice κ := by
  have h := Scales.constant_pos k 4
  unfold faceLossPrice
  positivity

namespace GridRun
variable (t : GridRun X Y c B β n)
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν]
  {D : Set (t.level 0).Links}

variable (s : t.Spacings z) (p : 0 < z 0)
include s p

theorem through_spacing (b : i ≤ n) :
    ∑ j ∈ Finset.range (i+1), z j ≤ 2 * z n := by
  rw [sum_range_succ]
  linarith only [t.sum_spacing s p b,t.growing s p b le_rfl]

theorem face_sum (b : i ≤ n) (k : 0 < κ) :
    ∑ j ∈ Finset.range (i+1), 9 * (t.level j).sites * Scales.tail κ (z j) ≤
      faceLossPrice κ * (t.level n).sites * z n ^ 4 := by
  let K := Scales.constant κ 4
  have e : 0 < K := Scales.constant_pos k _
  have f := (t.level n).sites_pos
  have g := t.positive s p (le_refl n)
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (t.through_spacing s p b)
    (show 0 ≤ 36 * K * (t.level n).sites * z n ^ 3 by positivity)) ?_)
  · rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have d := (Nat.le_of_lt_succ (mem_range.mp hj)).trans b
    have u := t.positive s p d
    have v := (t.level j).sites_pos
    calc
      _ ≤ 9 * (t.level j).sites * (K * z j ^ 4) :=
        mul_le_mul_of_nonneg_left (Scales.tail_le k u 4) (by positivity)
      _ = 9 * K * ((t.level j).sites * z j ^ 3) * z j := by ring
      _ ≤ 9 * K * (4 * ((t.level n).sites * z n ^ 3)) * z j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (t.volume s p d le_rfl) (by positivity)) u.le
      _ = _ := by ring
  exact le_of_eq (by unfold faceLossPrice K; ring)

theorem face_sum_exp (b : i ≤ n) (k : 0 < κ) (q : z n ≤ 1) :
    ∑ j ∈ Finset.range (i+1), 9 * (t.level j).sites * Scales.tail κ (z j) ≤
      faceLossPrice (κ/2) * (t.level n).sites * Scales.tail (κ/2) (z n) := by
  have f := (t.level n).sites_pos
  have g := t.positive s p (le_refl n)
  have a := faceLossPrice_pos (half_pos k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((t.face_sum s p b (half_pos k)).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ g.le q))) (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have d := (Nat.le_of_lt_succ (mem_range.mp hj)).trans b
  have e : Scales.tail κ (z j) =
      Scales.tail (κ/2) (z j) * Scales.tail (κ/2) (z j) := by
    unfold Scales.tail
    rw [← exp_add]
    exact congrArg exp (by ring)
  rw [e,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Weak.tail_mono (half_pos k) (t.positive s p d) (t.growing s p d le_rfl))
    (mul_nonneg (mul_nonneg (by norm_num) (t.level j).sites_nonneg) (exp_pos _).le)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
