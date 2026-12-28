import KSVacuum.NormalOverlap

/-!
# Dimension-free error for evaluating a conditional normal at a cell centre
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace KSVacuum.Initialization

theorem shift_integral (a b t : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    t * (∫ x, |gaussianPDFReal a v x - gaussianPDFReal b v x|) ≤
    2*(1-affinity a b v)+t^2 := by
  have p := integrable_gaussianPDFReal a v
  have q := integrable_gaussianPDFReal b v
  have r := integrable_gaussianPDFReal ((a+b)/2) v
  rw [← integral_const_mul]
  apply (integral_mono ((p.sub q).abs.const_mul t) (((p.add q).const_mul _).sub (r.const_mul _))
    (normal_mean_bound a b v t)).trans_eq
  simp only [Pi.sub_apply]
  rw [integral_sub ((p.add q).const_mul _) (r.const_mul _),integral_const_mul,integral_const_mul,
    show (∫ x, (gaussianPDFReal a v + gaussianPDFReal b v) x) = _ from integral_add p q]
  simp only [integral_gaussianPDFReal_eq_one _ hv]
  ring

theorem shift_cost (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x, |gaussianPDFReal a v x - gaussianPDFReal b v x|) ≤ 2 * (|a-b| / √v) := by
  by_cases h : a = b
  · simp [h]
  have vp : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let t := |a-b| / √v
  have ht : 0 < t := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by positivity)
  have k : t^2 = (a-b)^2 / v := by
    unfold t
    rw [div_pow,sq_abs,sq_sqrt vp.le]
  apply (mul_le_mul_iff_right₀ ht).mp
  apply (shift_integral a b t hv).trans
  change _ ≤ t * (2*t)
  rw [show t*(2*t)=2*t^2 by ring,k,affinity]
  have e := Real.add_one_le_exp (-(a-b)^2/(8*v))
  rw [show -(a-b)^2/(8*(v:ℝ)) = -((a-b)^2/(v:ℝ))/8 by ring] at *
  linarith [div_nonneg (sq_nonneg (a-b)) vp.le]

theorem shift_test (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ)
    (hf : Measurable f) (hf' : ∀ z, |f z| ≤ 1) :
    |(∫ z, f z ∂gaussianReal a v) - ∫ z, f z ∂gaussianReal b v| ≤ 2 * (|a-b| / √v) := by
  have int (m : ℝ) : Integrable (fun z => gaussianPDFReal m v z * f z) := by
    apply (integrable_gaussianPDFReal m v).mono' ((measurable_gaussianPDFReal _ _).mul hf).aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (hf' z))
  rw [integral_gaussianReal_eq_integral_smul hv,integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  rw [← integral_sub (int a) (int b),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono ((int a).sub (int b) |>.norm)
    ((integrable_gaussianPDFReal a v).sub (integrable_gaussianPDFReal b v) |>.abs) ?_).trans
      (shift_cost _ _ hv))
  intro z
  simp only [Pi.sub_apply]
  rw [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf' z)

end KSVacuum.Initialization
