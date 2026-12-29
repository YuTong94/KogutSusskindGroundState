import KSVacuum.RootedJetGridGeometric
import KSVacuum.VarianceSymmetryHistoryPropagation

/-!
# A common fourth-order error per terminal site for both history laws
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
variable {z : ℕ → ℝ} (s : t.Spacings z) (p : 0 < z 0)
  (a : i ≤ n) (b : j ≤ n)
variable {D E D₀ : ℝ} {cost : ℕ → ℝ}
  (d : 0 ≤ D) (w : ∀ j < n, cost j ≤ D) (d₀ : 0 ≤ D₀)
  (e : E ≤ D₀ * (t.level 0).sites * z 0 ^ 4)

namespace GridRun
include s p a d w

theorem expense_sum :
    (∑ j ∈ range i, GridMove.expense (t.level j) (z j) (cost j)) ≤
      4 * D * (t.level i).sites * z i ^ 4 := by
  have u := t.positive s p a
  have h := (t.level i).sites_pos
  calc
    _ ≤ ∑ j ∈ range i, (4 * D * (t.level i).sites * z i ^ 3) * z j := by
      apply sum_le_sum
      intro j hj
      have r := mem_range.mp hj
      exact t.cost_at s p r.le a d (w j (lt_of_lt_of_le r a))
    _ ≤ (4 * D * (t.level i).sites * z i ^ 3) * z i := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (t.sum_spacing s p a) (by positivity)
    _ = _ := by ring

include d₀ e in
theorem total_error :
    E + (∑ j ∈ range i, GridMove.expense (t.level j) (z j) (cost j)) ≤
      4 * (D₀+D) * (t.level i).sites * z i ^ 4 := by
  have u := t.positive s p a
  have h := (t.level i).sites_pos
  have r := e.trans (t.cost_at s p (Nat.zero_le i) a d₀ le_rfl)
  have g := r.trans (mul_le_mul_of_nonneg_left (t.growing s p (Nat.zero_le i) a) (by positivity))
  refine (add_le_add g (t.expense_sum s p a d w)).trans_eq ?_
  ring

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
