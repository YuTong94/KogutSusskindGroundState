import KSVacuum.RegularUpperHolderBound
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Counting the marked and unmarked factors of a compressed cycle
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten

variable {J : ℕ} [NeZero J] (S : Finset (ZMod J))

theorem split_weight (p L : ℝ) :
    (∑ i : ZMod J, if i ∈ S then 1/p else 1/L) =
      (S.card:ℝ)/p + ((J-S.card:ℕ):ℝ)/L := by
  rw [← sum_add_sum_compl S, sum_ite_of_true (fun i h => h),
    sum_ite_of_false (fun i h => mem_compl.mp h),sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_compl,ZMod.card]
  simp only [div_eq_mul_inv,one_mul]

theorem split_price {x Z : ℝ} (h : 0 ≤ x) (g : 0 ≤ Z) (p L : ℝ) :
    (∏ i : ZMod J, if i ∈ S then x ^ (1/p) else Z ^ (1/L)) =
      x ^ ((S.card:ℝ)/p) * Z ^ (((J-S.card:ℕ):ℝ)/L) := by
  rw [← prod_mul_prod_compl S,prod_ite_of_true (fun i h => h),
    prod_ite_of_false (fun i h => mem_compl.mp h),prod_const,prod_const,card_compl,
    ZMod.card,← rpow_mul_natCast h,← rpow_mul_natCast g]
  rw [mul_comm (1/p),mul_comm (1/L)]
  simp only [div_eq_mul_inv,one_mul]

theorem count_tendsto {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x))
    (k : ℕ) {p : ℝ} (q : 0 < p) :
    Tendsto (fun n => f n ^ ((k:ℝ)/p)) atTop (𝓝 (x ^ ((k:ℝ)/p))) := by
  rcases Nat.eq_zero_or_pos k with e|e
  · simp [e]
  exact h.rpow_const (.inr (by positivity))

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
