import KSVacuum.UnevenSaddle

/-!
# Comparison of two real time frequencies in the same slab norm
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

theorem stiffness_shift (hc : 0 < c) (hp : 0 ≤ p)
    (h : t ∈ Set.Icc (-1:ℝ) 1) (h' : t' ∈ Set.Icc (-1:ℝ) 1) :
    (stiffness c p t - stiffness c p t') * p^2 ≤ 4*c⁻¹ := by
  rcases hp.eq_or_lt with rfl|e
  · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity
  have z := mul_pos hc e
  have q : 0 ≤ sinh (c*p)-c*p := sub_nonneg.mpr (self_le_sinh_iff.mpr z.le)
  have l := stiffness_eq hc e t
  have r := stiffness_eq hc e t'
  unfold numerator at l r
  apply le_of_mul_le_mul_right _ (mul_pos hc (sinh_pos_iff.mpr z))
  rw [show 4*c⁻¹*(c*sinh (c*p)) = 4*sinh (c*p) by field_simp]
  linarith only [l,r,mul_le_mul_of_nonneg_right (show t-t' ≤ 2 by linarith [h.2,h'.1]) q,z]

theorem magnetic_bound (q z : Triple) : magnetic q z ≤ momentum q ^ 2 * square z := by
  let v : Triple := ![q 0,q 1,0]
  have e : magnetic v z = magnetic q z := rfl
  have s : square v = momentum q^2 := by simp [v,square,momentum_sq]
  have l := lagrange v z
  rw [e,s] at l
  linarith only [l,sq_nonneg ‖dot v z‖,show 0 ≤ electric v z by unfold electric; positivity]

include a a' in
theorem magnetic_shift (q z : Triple) :
    stiffness c (momentum q) t * magnetic q z ≤
    stiffness c (momentum q) t' * magnetic q z + 4*c⁻¹*square z := by
  have p : 0 ≤ momentum q := by unfold momentum; positivity
  have v := stiffness_shift a.length p a.cosine a'.cosine
  have q₀ : 0 ≤ magnetic q z := sq_nonneg _
  rcases le_total (stiffness c (momentum q) t) (stiffness c (momentum q) t') with h|h
  · refine le_trans (mul_le_mul_of_nonneg_right h q₀) (le_add_of_nonneg_right ?_)
    exact mul_nonneg (by have := a.length; positivity) (square_pos z)
  linarith only [mul_le_mul_of_nonneg_left (magnetic_bound q z) (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right v (square_pos z)]

theorem channel_shift (d e : ℂ) (h : ‖d‖ ≤ 2) (g : ‖e‖ ≤ 2) (x y : ℂ) :
    ‖d*x-y‖^2 ≤ 2*‖e*x-y‖^2 + 32*‖x‖^2 := by
  have z : ‖d-e‖^2 ≤ 16 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le d e).trans (add_le_add h g)) 2]
  rw [show d*x-y = e*x-y + (d-e)*x by ring]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
  apply (AxisMap.twice_sum _ _).trans
  rw [norm_mul,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right z (sq_nonneg ‖x‖)]

end KSVacuum.Uneven.Slab
