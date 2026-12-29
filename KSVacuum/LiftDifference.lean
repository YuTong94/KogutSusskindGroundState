import KSVacuum.CycleSum

/-!
# Uniform Sobolev cost per fine site of a commuting extension
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

namespace AxisMap
variable (g : AxisMap k)

theorem node_sq (u : ℤ → ℝ) (a : g.t j ≤ x) (b : x < g.t (j+1)) :
    g.node u x ^ 2 ≤ u j ^ 2 + u (j+1) ^ 2 := by
  rw [g.node_at u a b.le,delta]
  let p := rise k (x-g.t j)
  obtain ⟨l,h⟩ := rise_range k (x-g.t j)
  change (u j + p*(u (j+1)-u j))^2 ≤ _
  change 0 ≤ p at l
  change p ≤ 1 at h
  linarith only [mul_nonneg (mul_nonneg l (sub_nonneg.mpr h)) (sq_nonneg (u (j+1)-u j)),
    mul_nonneg l (sq_nonneg (u j)),mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (u (j+1)))]

theorem edge_sq (u : ℤ → ℝ) (a : g.t j ≤ x) (b : x < g.t (j+1)) :
    g.edge u x ^ 2 ≤ 625 * u j ^ 2 := by
  rw [edge,g.cell_eq a b,mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [sq_abs,show (25:ℝ)^2 = 625 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) (bump_bound g.admissible (x-g.t j)) 2)
    (sq_nonneg _)

theorem edge_deriv (hk : 100 ≤ k) (u : ℤ → ℝ) (a : g.t j ≤ x) (b : x < g.t (j+1)) :
    (k * delta (g.edge u) x)^2 ≤ 625^2 * u j^2 := by
  rw [delta,g.edge_at hk u (j := j) (by omega) (by omega),g.edge_at hk u a b.le,
    add_sub_right_comm,← sub_mul,← mul_assoc,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (by positivity) (bump_diff g.admissible _) _

def cost (k : ℕ) (u : ℤ → ℝ) (x : ℤ) := u x^2 + (k * delta u x)^2

theorem cost_bound (e : Bool) (u : ℤ → ℝ) (a : g.t j ≤ x) (b : x < g.t (j+1)) :
    cost k (g.lift e u) x ≤ 400000 * (u j^2+u (j+1)^2) := by
  cases e
  · simp only [cost,lift,Bool.false_eq_true,↓reduceIte,← g.commute]
    have w := g.edge_sq (delta u) a b
    rw [delta] at w
    linarith only [w,g.node_sq u a b,sq_nonneg (u (j+1)+u j),
      sq_nonneg (u j),sq_nonneg (u (j+1))]
  simp only [cost,lift,↓reduceIte]
  rcases g.admissible with e|hk
  · subst k
    have v : g.edge u (x+1)^2 ≤ 625 * (u j^2 + u (j+1)^2) := by
      by_cases h : x+1 < g.t (j+1)
      · linarith [g.edge_sq u (show g.t j ≤ x+1 by omega) h,sq_nonneg (u (j+1))]
      have q := (g.span (j+1)).1
      linarith only [g.edge_sq u (j := j+1) (x := x+1) (by omega) (by omega),sq_nonneg (u j)]
    rw [Nat.cast_one,one_mul,delta]
    linarith only [v,g.edge_sq u a b,sq_nonneg (g.edge u (x+1)+g.edge u x),
      sq_nonneg (u j),sq_nonneg (u (j+1))]
  linarith only [g.edge_sq u a b,g.edge_deriv hk u a b,sq_nonneg (u j),sq_nonneg (u (j+1))]

end AxisMap
end KSVacuum.Uneven
