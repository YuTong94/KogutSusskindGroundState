import KSVacuum.VarianceDerivative

/-!
# Comparing the logarithms without any ratio of extrema of the tilt
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def logRate (U : Fields I) (z t : ℝ) :=
  integral z (fun x => -residual U z t (radius t • x)*test U z t x) / total U z t

namespace Data
variable (h : Data p U) (v : CompactRange p) (hz : 0 < z) (hu : z ≤ 1)
include h v hz hu

theorem log_deriv (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => log (total U z r)) (logRate U z t) t :=
  (h.total_derivative v hz hu ht).log (h.total_pos v hz t).ne'

theorem log_rate (q : Price U D) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |logRate U z t| ≤ 82*D*z^4 := by
  rw [logRate,abs_div,abs_of_pos (h.total_pos v hz t),div_le_iff₀ (h.total_pos v hz t)]
  rw [total,integral,integral,← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (Integrable.const_mul (h.test_valid v hz t) _)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_pos (test_pos ..),
    abs_of_pos (density_pos ..),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (q.error h ⟨hz.le,hu⟩ ht _) (test_pos ..).le) (density_pos ..).le

theorem comparison (q : Price U D) :
    |log (total U z 1) - log (total U z 0)| ≤ 82*D*z^4 := by
  have c : ContinuousOn (fun r => log (total U z r)) (Set.Icc 0 1) :=
    (h.total_cont v hz).log (fun t _ => (h.total_pos v hz t).ne')
  obtain ⟨u,b,e⟩ := exists_hasDerivAt_eq_slope _ (logRate U z) zero_lt_one c
    (fun _ a => h.log_deriv v hz hu a)
  have a := h.log_rate v hz hu q (Set.Ioo_subset_Icc_self b)
  simpa only [e,sub_zero,div_one] using a

end Data

end KSVacuum.Perturbed.Variance
