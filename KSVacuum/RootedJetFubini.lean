import KSVacuum.RootedJetBound

/-!
# Absolute summability through an intermediate tensor level
-/

noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {j r : ℕ} {α C B p : ℝ} {x v : Energy.Lattice}
  {L : Slot → Slot → ℝ} {f : Slots r → ℝ}
variable (a : 0 < α) (h : 0 ≤ C) (hp : 2 ≤ p) (hr : 0 < r)
open Hessian.Cover
variable {K : Slots r → Slots r → ℝ} {D : ℝ}
variable {y : Energy.Lattice} {U : Slots r → Slots r → ℝ}
  (m : WeightedMatrix α x y K C) (n : WeightedMatrix α y v U D)
  (b : WithinBudget α x f B) (d : 0 ≤ D)

namespace WeightedMatrix

include a m n h d b

theorem double_sum (q : Slots r) :
    Summable (Function.uncurry (fun i t => f i * K i t * U t q)) := by
  have j := (b.mass.scale h).scale d
  apply j.absolute_blocks
  intro i
  refine ((m.terms f i).scale d).mono (fun _ => abs_nonneg _) (fun t => ?_)
  rw [abs_mul (f i * K i t)]
  refine (mul_le_mul_of_nonneg_left (((n t).plain a).single q)
    (abs_nonneg (f i*K i t))).trans_eq ?_
  ring

theorem contract (q : Slots r) :
    (∑' t, (∑' i, f i * K i t) * U t q) = ∑' i, f i * ∑' t, K i t * U t q := by
  simp only [← tsum_mul_right,← tsum_mul_left,← mul_assoc]
  exact (m.double_sum a h n b d q).tsum_comm

end WeightedMatrix

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
