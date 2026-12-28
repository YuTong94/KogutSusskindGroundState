import KSVacuum.SlabExpWeight

/-!
# A weighted change bound for positive finite sums
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {I J : Type} [Fintype I] [Fintype J]
open scoped InnerProductSpace ComplexConjugate
open LinearMap

theorem coefficient_shift {s t r : ℝ} (h : |s-t| ≤ r) (hr : r ≤ 1) :
    ‖(exp s:ℂ) * (exp (-t):ℂ) - 1‖ ≤ 2*r := by
  rw [← Complex.ofReal_mul, ← exp_add, ← sub_eq_add_neg, ← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (Real.abs_exp_sub_one_le (h.trans hr)).trans (by gcongr)

theorem positive_sum_change (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (x : I → ℂ) (s : ℝ) (t : I → ℝ) {r : ℝ} (hr : r ≤ 1)
    (e : ∀ i, a i ≠ 0 → |s-t i| ≤ r) :
    ‖(exp s:ℂ) * (∑ i, (a i:ℂ) * ((exp (-t i):ℂ) * x i)) - ∑ i, (a i:ℂ) * x i‖ ≤
      (2*r) * ‖∑ i, (a i:ℂ) * (‖x i‖:ℂ)‖ := by
  have u : ‖∑ i, (a i:ℂ) * (‖x i‖:ℂ)‖ = ∑ i, a i * ‖x i‖ := by
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (ha i) (norm_nonneg _))
  rw [u,mul_sum,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  by_cases k : a i = 0
  · simp [k]
  rw [show (exp s:ℂ) * ((a i:ℂ) * (↑(exp (-t i)) * x i)) - (a i:ℂ) * x i =
    ((exp s:ℂ)*(exp (-t i):ℂ)-1)*((a i:ℂ)*x i) by ring,
    norm_mul, norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (ha _)]
  exact mul_le_mul_of_nonneg_right (coefficient_shift (e i k) hr)
    (mul_nonneg (ha i) (norm_nonneg _))

def magnitude (x : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun i => (‖x i‖:ℂ)

theorem magnitude_norm (x : EuclideanSpace ℂ I) : ‖magnitude x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ => by
    change ‖(‖x i‖:ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_norm]

theorem positive_matrix_change {u : Weight (EuclideanSpace ℂ I)}
    {v : Weight (EuclideanSpace ℂ J)} {r : ℝ}
    {A : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ J}
    (h : ∀ x, ‖A x‖ ≤ 3*‖x‖) (hr : 0 ≤ r)
    (e : ∀ x j, ‖(conjugated u v A x - A x) j‖ ≤ 2*r*‖A (magnitude x) j‖) :
    Changes u v A (6*r) := by
  intro x
  have s := h (magnitude x)
  rw [magnitude_norm] at s
  apply le_trans _ (show 2*r*‖A (magnitude x)‖ ≤ 6*r*‖x‖ from by
    linarith only [mul_le_mul_of_nonneg_left s hr])
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (e x j) _

end KSVacuum.Uneven.Slab
