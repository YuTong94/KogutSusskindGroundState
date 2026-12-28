import KSVacuum.MarginalScore

/-!
# Normalization and locality of the marginal

A bound on the score integrated between any two points controls
log-density oscillation. Normalization then gives a pointwise bound
including at boundary points of the box.
-/

noncomputable section
open MeasureTheory Real Set Finset
namespace KSVacuum.Cube

theorem segment {f f' : ℝ → ℝ} {D : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |f' t| ≤ D) :
    |f 1 - f 0| ≤ D := by
  have e := Convex.norm_image_sub_le_of_norm_deriv_le (C := D)
    (fun t ht => (hd t ht).differentiableAt)
    (fun t ht => by rw [(hd t ht).deriv, Real.norm_eq_abs]; exact hb t ht)
    (convex_Icc (0:ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa using e

theorem score_sum {ι : Type*} [Fintype ι] {x u v : ι → ℝ} {D : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (he : ∀ i, |u i - v i| ≤ D) :
    |∑ i, x i * (u i - v i)| ≤ Fintype.card ι * D := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h (i : ι) : |x i * (u i - v i)| ≤ D := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans (he i)
  simpa using sum_le_sum (s := Finset.univ) (fun i _ => h i)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F G : Ω → ℝ} {D : ℝ}

theorem normalized_lower (hf : Integrable (fun ω => exp (F ω)) μ)
    (hg : Integrable (fun ω => exp (G ω)) μ)
    (hf' : (∫ ω, exp (F ω) ∂μ) = 1) (hg' : (∫ ω, exp (G ω) ∂μ) = 1)
    (x : Ω) (ho : ∀ y, F y - G y ≤ F x - G x + D) :
    -D ≤ F x - G x := by
  have e := integral_mono hf (hg.const_mul (exp (F x - G x + D))) (fun y => by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [ho y]))
  rw [hf',integral_const_mul,hg',mul_one,one_le_exp_iff] at e
  linarith

theorem marginal_ratio (hf : Integrable (fun ω => exp (F ω)) μ)
    (hg : Integrable (fun ω => exp (G ω)) μ)
    (hf' : (∫ ω, exp (F ω) ∂μ) = 1) (hg' : (∫ ω, exp (G ω) ∂μ) = 1)
    (hd : ∀ x y, ∃ f f' : ℝ → ℝ, f 0 = F x - G x ∧ f 1 = F y - G y ∧
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t) ∧ (∀ t ∈ Icc (0:ℝ) 1, |f' t| ≤ D))
    (x : Ω) : |F x - G x| ≤ D := by
  have h (y : Ω) : |F y - G y - (F x - G x)| ≤ D := by
    obtain ⟨f,f',ha,hb,hc,he⟩ := hd x y
    rw [← ha, ← hb]
    exact segment hc he
  apply abs_le.mpr
  constructor
  · exact normalized_lower hf hg hf' hg' x (fun y => by linarith [(abs_le.mp (h y)).2])
  · have e := normalized_lower hg hf hg' hf' (D := D) x
      (fun y => by linarith [(abs_le.mp (h y)).1])
    linarith

theorem collar_cost {γ A r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (h : 5 ≤ γ*A) :
    r⁻¹ * exp (-γ * (A*log (1/r))) ≤ r^4 := by
  rw [one_div,log_inv, inv_mul_le_iff₀ hr]
  have hl := log_nonpos hr.le hu
  have he : -γ * (A * -log r) ≤ 5*log r := by
    linarith [mul_le_mul_of_nonpos_right h hl]
  apply (exp_le_exp.mpr he).trans
  rw [show 5*log r = log (r^5) by rw [log_pow]; norm_num, exp_log (by positivity)]
  exact le_of_eq (by ring)

end KSVacuum.Cube
