import KSVacuum.GaussianRotation

/-!
# The mean-square chord and the energy along a quarter circle
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Set
open scoped InnerProductSpace
namespace KSVacuum.Gaussian

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}

theorem center [IsFiniteMeasure μ] (h : MemLp f 2 μ) (z : ℂ) :
    (∫ x, ‖z - f x‖^2 ∂μ) =
      μ.real univ * ‖z‖^2 - 2 * ⟪z,∫ x, f x ∂μ⟫_ℝ + ∫ x, ‖f x‖^2 ∂μ := by
  have a := h.integrable (by norm_num)
  have b := (a.const_inner (𝕜 := ℝ) z).const_mul 2
  simp only [norm_sub_sq_real]
  rw [integral_add ((integrable_const _).sub' b) h.norm.integrable_sq,
    integral_sub (integrable_const _) b,integral_const,smul_eq_mul,integral_const_mul,
    integral_inner a]

theorem secant_int [IsProbabilityMeasure μ] (h : MemLp f 2 μ) :
    Integrable (fun u : α × α => ‖f u.1 - f u.2‖^2) (μ.prod μ) :=
  ((h.comp_measurePreserving measurePreserving_fst).sub
    (h.comp_measurePreserving measurePreserving_snd)).norm.integrable_sq

theorem secant [IsProbabilityMeasure μ] (h : MemLp f 2 μ) :
    (∫ u : α × α, ‖f u.1 - f u.2‖^2 ∂μ.prod μ) =
      2 * ((∫ x, ‖f x‖^2 ∂μ) - ‖∫ x, f x ∂μ‖^2) := by
  have a := h.integrable (by norm_num)
  have b := (a.const_inner (𝕜 := ℝ) (∫ x, f x ∂μ)).const_mul 2
  rw [integral_prod _ (secant_int h)]
  simp only [center h,probReal_univ,one_mul,
    show ∀ y : ℂ, ⟪y,∫ x, f x ∂μ⟫_ℝ = ⟪∫ x, f x ∂μ,y⟫_ℝ from fun y => real_inner_comm _ _]
  rw [integral_add (h.norm.integrable_sq.sub' b) (integrable_const _),
    integral_sub h.norm.integrable_sq b,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_inner a,real_inner_self_eq_norm_sq]
  ring

theorem cauchy [IsFiniteMeasure μ] (h : MemLp f 2 μ) (hp : 0 < μ.real univ) :
    ‖∫ x, f x ∂μ‖^2 ≤ μ.real univ * ∫ x, ‖f x‖^2 ∂μ := by
  let z := (μ.real univ)⁻¹ • ∫ x, f x ∂μ
  have t : 0 ≤ ∫ x, ‖z - f x‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [center h] at t
  unfold z at t
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_self_eq_norm_sq] at t
  field_simp at t
  linarith

end KSVacuum.Gaussian
