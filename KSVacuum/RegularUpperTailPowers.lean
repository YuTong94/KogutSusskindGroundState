import KSVacuum.LogThreshold

/-!
# Exact powers for repeated marks and exceptional blocks, including zero probabilities
-/

noncomputable section
open Real Finset
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace RepeatedArray
variable {Z Z₁ Z₂ Z₃ M M₁ M₂ M₃ p p₁ p₂ p₃ p' p₁' p₂' p₃' k k₁ k₂ k₃ : ℝ}
  {X Y A B C D P Q E F G K a b c : ℝ}

variable {m n J : ℕ}

theorem repeated_power (p : 0 ≤ P) (j : 0 < J) (n : ℕ) :
    (P ^ J) ^ ((n:ℝ)/J) = P ^ n := by
  rw [← rpow_natCast_mul p,mul_div_cancel₀ _ (by positivity : (J:ℝ) ≠ 0),rpow_natCast]

theorem repeated_bound (u : 0 ≤ Q) (p : 0 ≤ P) (j : 0 < J) (w : 0 < n) (e : 0 ≤ E)
    (q : Q ≤ P ^ J) (a : A ≤ exp E * Q ^ ((n:ℝ)/J)) :
    A ≤ (exp E * P) ^ n := by
  rw [mul_pow]
  refine a.trans (mul_le_mul ?_ ?_ (rpow_nonneg u _) (pow_nonneg (exp_pos _).le _))
  · rw [← exp_natCast_mul]
    exact exp_le_exp.mpr (le_mul_of_one_le_left e (by exact_mod_cast w))
  exact (rpow_le_rpow u q (by positivity)).trans_eq (repeated_power p j n)

theorem ordinary_power (p : 0 ≤ P) (m₀ : 0 < m) (e : J = 8*m) :
    (P ^ J) ^ (1 - 1/(m:ℝ)) = P ^ (J-8) := by
  have h : 8 ≤ J := by omega
  rw [← rpow_natCast_mul p,← rpow_natCast P (J-8),Nat.cast_sub h]
  refine congrArg (fun x : ℝ => P ^ x) ?_
  subst J
  push_cast
  field_simp

theorem exceptional_power (p : 0 ≤ P) (q : 0 ≤ Q) (u : 0 ≤ B) (m₀ : 0 < m)
    (e : J = 8*m) (h : A ≤ (P ^ J) ^ (1 - 1/(m:ℝ)) * B ^ (1/(m:ℝ)))
    (t : B ≤ (exp E * Q)^m) :
    A ≤ P ^ (J-8) * (exp E * Q) := by
  rw [ordinary_power p m₀ e] at h
  refine h.trans (mul_le_mul_of_nonneg_left
    ((rpow_le_rpow u t (by positivity)).trans_eq ?_) (pow_nonneg p _))
  simpa only [Nat.cast_one,pow_one] using
    repeated_power (mul_nonneg (exp_pos E).le q) m₀ 1

end RepeatedArray

end KSVacuum.Haar.Forest.Rect.Mesh
