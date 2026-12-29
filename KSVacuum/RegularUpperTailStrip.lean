import KSVacuum.LogThreshold

/-!
# Normalization of a strip comparison before taking marked logarithms
-/

noncomputable section
open Real Finset
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace RepeatedArray
variable {Z Z₁ Z₂ Z₃ M M₁ M₂ M₃ p p₁ p₂ p₃ p' p₁' p₂' p₃' k k₁ k₂ k₃ : ℝ}
  {X Y A B C D P Q E F G K a b c : ℝ}

def correction (Z Z₁ p p' : ℝ) := log Z₁ - (p'/p) * log Z

theorem normalization (u : 0 < Z) (v : 0 < Z₁) (q : 0 < p') :
    exp ((k/p') * correction Z Z₁ p p') =
      Z₁ ^ (k/p') * Z ^ (1-k/p) / Z := by
  rw [correction,rpow_def_of_pos v,rpow_def_of_pos u,← exp_add,
    ← exp_log u,log_exp,← exp_sub]
  exact congrArg exp (by field_simp; ring)

/-- No marked weight is required to be positive. -/
theorem normalize (u : 0 < Z) (v : 0 < Z₁) (q : 0 < p') (h : 0 ≤ M₁)
    (s : M ≤ M₁ ^ (k/p') * Z ^ (1-k/p)) :
    M/Z ≤ exp ((k/p') * correction Z Z₁ p p') * (M₁/Z₁) ^ (k/p') := by
  refine (div_le_div_of_nonneg_right s u.le).trans_eq ?_
  rw [normalization u v q,div_rpow h v.le]
  have e := rpow_pos_of_pos v (k/p')
  field_simp

theorem chain (u : 0 ≤ B) (v : 0 ≤ C) (p : 0 ≤ a)
    (s : A ≤ exp X * B ^ a) (t : B ≤ exp Y * C ^ b) :
    A ≤ exp (X + a * Y) * C ^ (a * b) := by
  refine s.trans ((mul_le_mul_of_nonneg_left (rpow_le_rpow u t p) (exp_pos _).le).trans_eq ?_)
  rw [mul_rpow (exp_pos _).le (rpow_nonneg v _),rpow_def_of_pos (exp_pos Y),
    log_exp,exp_add,mul_assoc]
  rw [mul_comm Y a,mul_comm a b,rpow_mul v]

end RepeatedArray

end KSVacuum.Haar.Forest.Rect.Mesh
