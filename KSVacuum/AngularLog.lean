import KSVacuum.Transverse

/-!
# Angular logarithms for SU(2)

The shortest logarithm has length equal to the radius-two distance.
At the antipode only existence and length are needed. Away from it, the
logarithm in the open angular ball of radius 2π is unique.
-/

noncomputable section
open scoped Quaternion
open NormedSpace
namespace KSVacuum

theorem im_norm {q : ℍ} (hq : ‖q‖ = 1) : ‖q.im‖ = Real.sin (Real.arccos q.re) := by
  have e := norm_add_sq_real (q.re:ℍ) q.im
  rw [Quaternion.re_add_im, hq, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs] at e
  have z : inner ℝ (q.re:ℍ) q.im = 0 := by simp [Quaternion.inner_def]
  rw [z] at e
  rw [Real.sin_arccos, ← show ‖q.im‖^2 = 1 - q.re^2 by linarith, Real.sqrt_sq (norm_nonneg _)]

theorem im_direction (q : ℍ) : ∃ d : ℍ, d.re = 0 ∧ ‖d‖ = 1 ∧ ‖q.im‖ • d = q.im := by
  by_cases h : q.im = 0
  · let i : ℍ := ⟨0,1,0,0⟩
    refine ⟨i,rfl,?_,by simp [h]⟩
    have e := real_inner_self_eq_norm_sq i
    rw [Quaternion.inner_def, show (i * star i).re = 1 by norm_num [Quaternion.re_mul,i]] at e
    nlinarith [norm_nonneg i]
  · have hp := norm_pos_iff.mpr h
    refine ⟨‖q.im‖⁻¹ • q.im, by simp, ?_, smul_inv_smul₀ hp.ne' _⟩
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']

theorem exists_angular_log {q : ℍ} (hq : ‖q‖ = 1) :
    ∃ a : ℍ, a.re = 0 ∧ ‖a‖ = roundDistance q ∧ exp ((1/2:ℝ) • a) = q := by
  obtain ⟨d,h₁,h₂,h₃⟩ := im_direction q
  have hr := abs_real_inner_le_norm q (1:ℍ)
  rw [Quaternion.inner_def, star_one, mul_one, hq, norm_one, one_mul, abs_le] at hr
  let θ := Real.arccos q.re
  have ht : 0 ≤ θ := Real.arccos_nonneg _
  refine ⟨(2*θ) • d, by simp [h₁], ?_, ?_⟩
  · rw [norm_smul_of_nonneg (by positivity), h₂, mul_one]
    rfl
  · rw [smul_smul, show 1/2 * (2*θ) = θ by ring, Quaternion.exp_of_re_eq_zero _ (by simp [h₁]),
      norm_smul_of_nonneg ht, h₂, mul_one, Real.cos_arccos hr.1 hr.2, smul_smul]
    have e : Real.sin θ / θ * θ = ‖q.im‖ := by
      rw [im_norm hq]
      by_cases he : θ = 0
      · change Real.sin θ / θ * θ = Real.sin θ
        simp [he]
      · exact div_mul_cancel₀ _ he
    rw [e, h₃, Quaternion.re_add_im]

/-- A deterministic choice can be used even for configurations outside
the coordinate chart. No continuity at the antipode is asserted. -/
def angularLog (q : ℍ) :=
  if h : ‖q‖ = 1 then (exists_angular_log h).choose else 0

theorem angularLog_spec {q : ℍ} (h : ‖q‖ = 1) :
    (angularLog q).re = 0 ∧ ‖angularLog q‖ = roundDistance q ∧
    exp ((1/2:ℝ) • angularLog q) = q := by
  rw [angularLog, dite_eq_left h]
  exact (exists_angular_log h).choose_spec

@[simp] theorem angularLog_one : angularLog 1 = 0 := by
  rw [← norm_eq_zero, (angularLog_spec norm_one).2.1]
  simp [roundDistance]

theorem round_exp {a : ℍ} (ha : a.re = 0) (hb : ‖a‖ ≤ 2*Real.pi) :
    roundDistance (exp ((1/2:ℝ) • a)) = ‖a‖ := by
  rw [roundDistance, Quaternion.exp_of_re_eq_zero _ (by simp [ha]),
    Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, ha, smul_zero, smul_zero, add_zero,
    norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  change 2 * Real.arccos (Real.cos (1/2 * ‖a‖)) = _
  rw [Real.arccos_cos (by positivity) (by linarith)]
  ring

theorem angularLog_exp {a : ℍ} (ha : a.re = 0) (hb : ‖a‖ < 2*Real.pi) :
    angularLog (exp ((1/2:ℝ) • a)) = a := by
  let q := exp ((1/2:ℝ) • a)
  obtain ⟨hr,hn,he⟩ := angularLog_spec (angular_exp_norm ha (1/2))
  rw [round_exp ha hb.le] at hn
  by_cases h : a = 0
  · simp [h]
  have hl := norm_pos_iff.mpr h
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < 1/2 * ‖a‖ by positivity) (by linarith)
  change exp ((1/2:ℝ) • angularLog q) = exp ((1/2:ℝ) • a) at he
  change (angularLog q).re = 0 at hr
  change ‖angularLog q‖ = ‖a‖ at hn
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [hr]),
    Quaternion.exp_of_re_eq_zero _ (by simp [ha]),
    norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), hn, add_right_inj,
    smul_smul, smul_smul] at he
  exact smul_right_injective ℍ (by positivity : Real.sin (1/2*‖a‖)/(1/2*‖a‖)*(1/2) ≠ 0) he

end KSVacuum
