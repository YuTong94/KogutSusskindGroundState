import KSVacuum.ModeGradient

/-!
# Ground-state transform of the form

Lebesgue coordinates are the residual links. The probability on
the right hand side is the full correlated normal used in the sampler.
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

open scoped ENNReal

theorem amplitude_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Residual N → F) :
    (∫ y, g y ∂Initialization.normal (covariance hn hm x)) = ∫ y, r.amplitude y ^ 2 • g y := by
  have h := (r.continuous.measurable.pow_const (2:ℕ)).ennreal_ofReal
  rw [r.density,integral_withDensity_eq_integral_toReal_smul h
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem vacuum_product (hx : 0 < x) (h : ContDiff ℝ 1 f) (y : Residual N) (i : Index N) :
    fderiv ℝ (r.amplitude • f) y (line hn hm i) +
        score hn hm x i y • (r.amplitude • f) y =
      r.amplitude y • fderiv ℝ f y (line hn hm i) := by
  have p := ((amplitude_smooth hn hm r).differentiable (by norm_num) y).hasFDerivAt
  rw [(p.smul (h.differentiable (by norm_num) y).hasFDerivAt).fderiv]
  change r.amplitude y • fderiv ℝ f y (line hn hm i) +
    fderiv ℝ r.amplitude y (line hn hm i) • f y + _ = _
  rw [amplitude_score hn hm r hx,neg_mul,neg_smul,mul_smul,Pi.smul_apply',add_assoc,
    neg_add_cancel,add_zero]

theorem vacuum_norm (f : Residual N → ℂ) :
    (∫ y, ‖(r.amplitude • f) y‖^2) =
      ∫ y, ‖f y‖^2 ∂normal (covariance hn hm x) := by
  rw [amplitude_integral hn hm r]
  simp only [Pi.smul_apply',norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,smul_eq_mul]

theorem vacuum_energy (hx : 0 < x) (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    (∫ y, density hn hm x (r.amplitude • f) y) =
      vacuumEnergy hn R₀ 1 * (∫ y, ‖f y‖^2 ∂normal (covariance hn hm x)) +
        x/2 * ∫ y, grad hn hm f y ∂normal (covariance hn hm x) := by
  rw [square_identity hn hm hx ((amplitude_smooth hn hm r).smul h) k.smul_left,
    vacuum_norm hn hm r,amplitude_integral hn hm r (grad hn hm f)]
  simp only [annihilate,vacuum_product hn hm r hx h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    grad,smul_eq_mul,mul_sum]

end KSVacuum.Well
