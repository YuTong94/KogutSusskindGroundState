import KSVacuum.GroundTransform

/-!
# Gaussian variance bound with the transverse kinetic metric
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped InnerProductSpace
namespace KSVacuum.Well
open Initialization Oscillator

variable {N m : ℕ} (hn : 0 < N) (hm : 1 < m) {x l u : ℝ} {f : Residual N → ℂ}

local notation "R₀" => Sigma.snd (Plan.manuscript m hm N)
local notation "β₀" => basis hn R₀ 1
local notation "ω₀" => freq hn R₀ 1

variable (r : Range (covariance hn hm x) l u)

open Gaussian

theorem grad_cont (h : ContDiff ℝ 1 f) : Continuous (grad hn hm f) := by
  apply continuous_finsetSum
  intro i _
  exact ((h.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow _

theorem grad_int (μ : Measure (Residual N)) [IsFiniteMeasureOnCompacts μ]
    (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    Integrable (grad hn hm f) μ := by
  apply integrable_finsetSum
  intro i _
  have d : Continuous (fun y => fderiv ℝ f y (line hn hm i)) :=
    (h.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact (d.memLp_of_hasCompactSupport ((k.fderiv ℝ).comp_left
    (g := fun M : Residual N →L[ℝ] ℂ => M (line hn hm i)) rfl)).norm.integrable_sq

include r in
theorem normal_gap (hx : 0 < x) (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    18/25 * ((∫ y, ‖f y‖^2 ∂Initialization.normal (covariance hn hm x)) -
      ‖∫ y, f y ∂Initialization.normal (covariance hn hm x)‖^2) ≤
        x/2 * ∫ y, grad hn hm f y ∂Initialization.normal (covariance hn hm x) := by
  let F := r.factor.toContinuousLinearEquiv.toContinuousLinearMap
  let b := stdOrthonormalBasis ℝ (Residual N)
  have hf : ContDiff ℝ 1 (f ∘ F) := h.comp F.contDiff
  have kf : HasCompactSupport (f ∘ F) := k.comp_homeomorph r.factor.toContinuousLinearEquiv.toHomeomorph
  have a := poincare_bound b hf kf
  have p : MeasurePreserving F (stdGaussian (Residual N)) (Initialization.normal (covariance hn hm x)) :=
    ⟨F.continuous.measurable,r.factor_map⟩
  rw [← p.map_eq,integral_map p.measurable.aemeasurable
    (f := fun y => ‖f y‖^2) (h.continuous.norm.pow 2).aestronglyMeasurable,
    integral_map p.measurable.aemeasurable h.continuous.aestronglyMeasurable,
    integral_map p.measurable.aemeasurable (grad_cont hn hm h).aestronglyMeasurable,
    show (18/25:ℝ) = 9/10*(4/5) by norm_num,mul_assoc]
  apply (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 9/10)).trans
  have i : Integrable (Gaussian.gradientSq b (f ∘ F)) (stdGaussian (Residual N)) :=
    (directional_int hf kf).integral_prod_left.congr
      (ae_of_all _ fun y => gradient_moment b _ y)
  have j := p.integrable_comp_of_integrable (grad_int hn hm _ h k)
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono (i.const_mul _) (j.const_mul _)
  intro y
  have e := (h.differentiable (by norm_num) (F y)).hasFDerivAt.comp y F.hasFDerivAt
  simp only [Gaussian.gradientSq,e.fderiv]
  exact complex_bound hn hm r b hx (fderiv ℝ f (F y))

end KSVacuum.Well
