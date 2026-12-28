import KSVacuum.TiltVariance

/-!
# Interpolating two conditional potentials on the same box

The exponential tilt is in the direction X = E₂ − E₁. We can take
the interpolation parameter from 0 to −1/r and use the covariance
directly. Normalization is differentiated as well.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ProbabilityTheory
namespace KSVacuum.Cube
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {A B : ℝ}

def moment (μ : Measure Ω) (X Y : Ω → ℝ) (t : ℝ) := ∫ ω, Y ω * exp (t * X ω) ∂μ

theorem moment_derivative (hx : Measurable X) (hy : Measurable Y)
    (hX : ∀ ω, |X ω| ≤ A) (hY : ∀ ω, |Y ω| ≤ B) (t : ℝ) :
    HasDerivAt (moment μ X Y) (moment μ X (Y*X) t) t := by
  let b := exp ((|t|+1)*A)
  have h (s : ℝ) (hs : s ∈ Metric.ball t 1) (ω : Ω) : exp (s*X ω) ≤ b := by
    apply exp_le_exp.mpr
    have he : |s| ≤ |t|+1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith [abs_sub_abs_le_abs_sub s t]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul he (hX ω) (abs_nonneg _) (by positivity)))
  have hi : Integrable (fun ω => Y ω * exp (t*X ω)) μ := by
    apply (integrable_const (B*b)).mono' (by fun_prop)
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul (hY ω) (h _ (Metric.mem_ball_self (by norm_num)) ω)
      (exp_pos _).le ((abs_nonneg _).trans (hY ω))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s ω => Y ω * exp (s*X ω)) (F' := fun s ω => (Y*X) ω * exp (s*X ω))
    (Metric.ball_mem_nhds t (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun _ => by fun_prop) hi (by fun_prop) ?_
    (integrable_const (B*A*b)) ?_).2
  · refine Eventually.of_forall fun ω s hs => ?_
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have hp := (abs_nonneg _).trans (hY ω)
    have hq := (abs_nonneg _).trans (hX ω)
    exact mul_le_mul (mul_le_mul (hY ω) (hX ω) (abs_nonneg _) hp) (h _ hs ω)
      (exp_pos _).le (by positivity)
  · refine Eventually.of_forall fun ω s _ => ?_
    have e := (((hasDerivAt_id' s).mul_const (X ω)).exp).const_mul (Y ω)
    simpa only [Pi.mul_apply, one_mul, mul_assoc, mul_comm, mul_left_comm] using e

omit [IsProbabilityMeasure μ] in
theorem tilted_average (μ : Measure Ω) (X Y : Ω → ℝ) (t : ℝ) :
    (∫ ω, Y ω ∂μ.tilted (fun ω => t * X ω)) = moment μ X Y t / mgf X μ t := by
  rw [integral_tilted_mul_eq_mgf, moment, ← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by dsimp only; rw [smul_eq_mul]; ring

theorem mean_derivative (hx : Measurable X) (hy : Measurable Y)
    (hX : ∀ ω, |X ω| ≤ A) (hY : ∀ ω, |Y ω| ≤ B) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω, Y ω ∂μ.tilted (fun ω => s * X ω))
      (covariance Y X (μ.tilted (fun ω => t * X ω))) t := by
  have hi := exp_integrable (μ := μ) hx.aemeasurable (Eventually.of_forall hX)
  have he : integrableExpSet X μ = univ := eq_univ_of_forall hi
  let ν := μ.tilted (fun ω => t * X ω)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (hi t)
  have hp := mgf_pos (hi t)
  have h1 : MemLp X 2 ν :=
    MemLp.of_bound hx.aestronglyMeasurable A (Eventually.of_forall fun ω => hX ω)
  have h2 : MemLp Y 2 ν :=
    MemLp.of_bound hy.aestronglyMeasurable B (Eventually.of_forall fun ω => hY ω)
  rw [covariance_eq_sub h2 h1]
  dsimp only [ν]
  simp_rw [tilted_average]
  have e : HasDerivAt (mgf X μ) (moment μ X X t) t := hasDerivAt_mgf (by simp [he])
  convert (moment_derivative (μ := μ) hx hy hX hY t).div e hp.ne' using 1
  field_simp

theorem interpolate_expectation (hx : Measurable X) (hy : Measurable Y)
    (hX : ∀ ω, |X ω| ≤ A) (hY : ∀ ω, |Y ω| ≤ B) {r M : ℝ} (hr : 0 < r)
    (he : ∀ t ∈ Icc (-1/r) 0, |covariance Y X (μ.tilted (fun ω => t*X ω))| ≤ r*M) :
    |(∫ ω, Y ω ∂μ.tilted (fun ω => -1/r * X ω)) -
      (∫ ω, Y ω ∂μ.tilted (fun ω => 0 * X ω))| ≤ M := by
  have hn : -1/r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hr.le
  have h := mean_derivative (μ := μ) hx hy hX hY
  have e := Convex.norm_image_sub_le_of_norm_deriv_le (C := r*M)
    (fun t _ => (h t).differentiableAt)
    (fun t ht => by rw [(h t).deriv, Real.norm_eq_abs]; exact he t ht)
    (convex_Icc (-1/r) 0) (right_mem_Icc.mpr hn) (left_mem_Icc.mpr hn)
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonpos hn,
    show r*M * -(-1/r) = M by field_simp] at e

end KSVacuum.Cube
