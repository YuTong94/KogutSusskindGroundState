import KSVacuum.DensityRatio

/-!
# Boundary effects on a rectangular conditional law

In one coordinate let F be the log marginal density. The adjacent
interval has length r. Its small mass controls r times the endpoint
density, exactly the factor needed in the gradient identity.
-/

noncomputable section
open MeasureTheory Real Set
namespace KSVacuum.Cube

theorem endpoint_mass {a b z r C : ℝ} (hr : 0 < r) (he : b-a = r)
    (hz : z ∈ Icc a b) {F : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ F x)
    (hc : ∀ x ∈ Icc a b, |deriv F x| ≤ C/r) :
    r * exp (F z) ≤ exp C * ∫ x in Icc a b, exp (F x) := by
  have hi : IntegrableOn (fun x => exp (F x)) (Icc a b) volume := (continuous_exp.comp_continuousOn (fun x hx => (hd x hx).continuousAt.continuousWithinAt :
    ContinuousOn F (Icc a b))).integrableOn_Icc
  have k : ∀ x ∈ Icc a b, exp (F z) ≤ exp C * exp (F x) := by
    intro x hx
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hd (fun y hy => by
      rw [Real.norm_eq_abs]; exact hc y hy) (convex_Icc _ _) hx hz
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
    have h₁ : |z-x| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hz.2,hx.1],by linarith [hx.2,hz.1]⟩
    have h₂ := mul_le_mul_of_nonneg_left h₁ ((abs_nonneg _).trans (hc x hx))
    rw [div_mul_cancel₀ _ hr.ne'] at h₂
    rw [← exp_add,exp_le_exp]
    linarith [le_abs_self (F z-F x)]
  have e := integral_mono_ae (integrable_const (exp (F z))) (hi.const_mul C.exp)
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono k)
  rw [setIntegral_const, smul_eq_mul,volume_real_Icc,he,max_eq_left hr.le] at e
  rwa [← integral_const_mul]

theorem boundary_gradient {a b r M : ℝ} (hr : 0 < r) {F G : ℝ → ℝ}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt F (-G x/r) x)
    (hi : IntervalIntegrable (fun x => G x * exp (F x)) volume a b)
    (ha : r * exp (F a) ≤ M) (hb : r * exp (F b) ≤ M) :
    |∫ x in a..b, G x * exp (F x)| ≤ M := by
  have he : ∀ x ∈ uIcc a b, HasDerivAt (fun y => exp (F y))
      ((-1/r)*(G x * exp (F x))) x := by
    intro x hx
    convert (hd x hx).exp using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt he (hi.const_mul (-1/r))
  rw [intervalIntegral.integral_const_mul] at h
  field_simp at h
  have h₁ := mul_pos hr (exp_pos (F a))
  have h₂ := mul_pos hr (exp_pos (F b))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end KSVacuum.Cube
