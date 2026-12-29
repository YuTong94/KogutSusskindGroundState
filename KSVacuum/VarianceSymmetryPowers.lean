import KSVacuum.VarianceSymmetryLoss

/-!
# The powers of the five Taylor remainders after the change of scale
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k j : ℕ} {z C E Q Λ : ℝ} {ε : ℕ → ℝ}

theorem orderLoss_four (hz : 0 < z)
    (e : ∀ j ≤ 4, ε j ≤ C * z^(5-j)) :
    orderLoss z ε ≤ (5*C) * z^4 := by
  have a : ε 0 / z ≤ C * z^4 := by
    rw [div_le_iff₀ hz, mul_assoc, ← pow_succ]
    exact e 0 (by decide)
  have b : ∑ i ∈ range 4, z^i * ε (i+1) ≤ ∑ _ ∈ range 4, C * z^4 := by
    apply sum_le_sum
    intro i hi
    have d := mem_range.mp hi
    refine (mul_le_mul_of_nonneg_left (e (i+1) d) (pow_nonneg hz.le i)).trans_eq ?_
    rw [mul_left_comm, ← pow_add, show i + (5-(i+1)) = 4 by omega]
  refine (add_le_add a b).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem cellLoss_four (hk : 0 < k) (hz : 0 < z)
    (e : ∀ j ≤ 4, ε j ≤ C * z^(5-j)) (q : Q ≤ E * z^5) :
    cellLoss k z Q ε ≤ (5*C + E/k) * z^4 := by
  rw [cellLoss,add_mul]
  refine add_le_add (orderLoss_four hz e) ?_
  have pk : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [div_le_iff₀ (mul_pos pk hz)]
  exact q.trans_eq (by field_simp)

/-- The slack in the exponent permits all logarithmic factors to be absorbed
by replacing the angular exponent 49/100 with 46/100 uniformly in the order. -/
theorem taylor_power (hz : 0 < z) (u : z ≤ 1) (hj : j ≤ 4)
    (hΛ : 0 ≤ Λ) (b : Λ ≤ z^((46:ℝ)/100)) :
    Λ^(11-2*j) ≤ z^(5-j) := by
  refine (pow_le_pow_left₀ hΛ b _).trans ?_
  rw [← rpow_mul_natCast hz.le, ← rpow_natCast z (5-j)]
  apply rpow_le_rpow_of_exponent_ge hz u
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem taylor_power_tail (hz : 0 < z) (u : z ≤ 1) (hj : j ≤ 4)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (b : Λ ≤ z^((46:ℝ)/100))
    (q : Q ≤ z^5) :
    E * Q + C * Λ^(11-2*j) ≤ (E+C) * z^(5-j) := by
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (q.trans (pow_le_pow_of_le_one hz.le u (Nat.sub_le 5 j))) hE)
    (mul_le_mul_of_nonneg_left (taylor_power hz u hj hΛ b) hC)

end KSVacuum.Haar.Forest.Rect.Mesh
