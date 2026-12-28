import KSVacuum.GaussianPoincare
import KSVacuum.GroundExponent
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Creation operator identity for smooth complex test waves

One integration by parts suffices for each mode, in the original
residual Lebesgue coordinates. No diagonal Jacobian occurs.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped InnerProductSpace
namespace KSVacuum.Well
set_option maxHeartbeats 125000
open Initialization Oscillator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {f : E → ℂ} (v : E) (L : E →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] in
theorem partial_int (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    Integrable (fun x => ‖fderiv ℝ f x v‖^2) := by
  have c := (h.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := v))
  exact (c.memLp_of_hasCompactSupport ((k.fderiv ℝ).comp_left
    (g := fun M : E →L[ℝ] ℂ => M v) rfl)).norm.integrable_sq

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem product_int {W : E → ℝ} (hw : Continuous W) (h : Continuous f) (k : HasCompactSupport f) :
    Integrable (fun x => W x * ‖f x‖^2) := by
  have u : Continuous (fun x => W x * ‖f x‖^2) := by fun_prop
  have d : HasCompactSupport (fun x => ‖f x‖^2) :=
    k.comp_left (g := fun z => ‖z‖^2) (by simp)
  exact u.integrable_of_hasCompactSupport (d.mul_left (f := W))

theorem cross_term (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    (∫ x, L x * (2 * ⟪f x,fderiv ℝ f x v⟫_ℝ)) = -L v * ∫ x, ‖f x‖^2 := by
  let g := fun x => ‖f x‖^2
  have c : ContDiff ℝ 1 g := h.norm_sq (𝕜 := ℝ)
  have d : HasCompactSupport g := k.comp_left (g := fun z => ‖z‖^2) (by simp)
  have a (x : E) : fderiv ℝ (⇑L) x v = L v := by rw [L.hasFDerivAt.fderiv]
  have b (x : E) : fderiv ℝ g x v = 2 * ⟪f x,fderiv ℝ f x v⟫_ℝ := by
    rw [((h.differentiable (by norm_num) x).hasFDerivAt.norm_sq).fderiv]
    simp [innerSL_apply_apply,two_mul]; ring
  have r : Integrable (fun x => fderiv ℝ (⇑L) x v * g x) := by
    simp_rw [a]
    exact (c.continuous.integrable_of_hasCompactSupport d).const_mul _
  have t : Integrable (fun x => L x * fderiv ℝ g x v) := by
    have w := (c.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := v))
    exact (L.continuous.mul w).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := ⇑L) ((d.fderiv ℝ).comp_left
        (g := fun M : E →L[ℝ] ℝ => M v) rfl))
  have z : Integrable (fun x => L x * g x) :=
    (L.continuous.mul c.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := ⇑L) d)
  have q := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable r t z
    (fun x _ => L.differentiableAt) (fun x _ => c.differentiable (by norm_num) x)
  simp_rw [a,b,integral_const_mul] at q
  rw [neg_mul]
  exact q

theorem complete_square (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    (∫ x, ‖fderiv ℝ f x v + L x • f x‖^2) + L v * (∫ x, ‖f x‖^2) =
      ∫ x, ‖fderiv ℝ f x v‖^2 + (L x)^2 * ‖f x‖^2 := by
  have d : Continuous (fun x => fderiv ℝ f x v) :=
    (h.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have i : Integrable (fun x => L x * (2 * ⟪f x,fderiv ℝ f x v⟫_ℝ)) := by
    have c : Continuous (fun x => L x * (2 * ⟪f x,fderiv ℝ f x v⟫_ℝ)) := by
      exact L.continuous.mul (continuous_const.mul (h.continuous.inner (𝕜 := ℝ) d))
    apply c.integrable_of_hasCompactSupport
    apply k.mono
    intro x hx e
    apply hx
    simp [e]
  have p : Integrable (fun x => (L x)^2 * ‖f x‖^2) :=
    product_int (W := fun x => (L x)^2) (by fun_prop) h.continuous k
  have e (x : E) : ‖fderiv ℝ f x v + L x • f x‖^2 =
      (‖fderiv ℝ f x v‖^2 + (L x)^2 * ‖f x‖^2) + L x * (2 * ⟪f x,fderiv ℝ f x v⟫_ℝ) := by
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
      real_inner_comm (f x)]
    ring
  simp_rw [e]
  have z : Integrable (fun x => ‖fderiv ℝ f x v‖^2 + (L x)^2 * ‖f x‖^2) :=
    (partial_int v h k).add p
  rw [integral_add z i,cross_term v L h k]
  ring

end KSVacuum.Well
