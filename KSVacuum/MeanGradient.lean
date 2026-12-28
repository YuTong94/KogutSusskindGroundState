import KSVacuum.TiltVariance
import KSVacuum.InverseDecay

/-!
# Locating the conditional mean by the gradient equation

A diagonal majorant of the second-order Taylor remainder is sufficient.
Only individual variances enter. Interpolation closes the estimate
simultaneously on all coordinates using the supremum norm.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
namespace KSVacuum.Cube

variable {ι Ω : Type*} [Fintype ι]

theorem majorize (B : ι → ι → ℝ) (hB : ∀ i j, 0 ≤ B i j) (x : ι → ℝ) :
    (∑ i, ∑ j, B i j * |x i| * |x j|) ≤
      ∑ i, ((∑ j, B i j) + (∑ j, B j i))/2 * x i^2 := by
  calc
    _ ≤ ∑ i, ∑ j, (B i j * x i^2 / 2 + B i j * x j^2 / 2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have e : 2*|x i| * |x j| ≤ x i^2+x j^2 := by
        nlinarith [sq_nonneg (|x i| - |x j|),sq_abs (x i),sq_abs (x j)]
      linarith only [mul_le_mul_of_nonneg_left e (hB i j)]
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun i j => B i j * x j^2/2), ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_div, ← sum_mul, ← sum_div, ← sum_mul]
      ring

theorem mean_gradient [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {Y : Ω → ℝ} {W L : ι → ℝ} {g M b v : ℝ}
    (hi : ∀ i, Integrable (X i) μ) (hi' : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (hy : Integrable Y μ) (hx : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hv : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) ≤ v) (hv' : 0 ≤ v)
    (hb : |∫ ω, Y ω ∂μ| ≤ b)
    (hw : ∀ i, 0 ≤ W i) (hm : ∑ i, W i ≤ M)
    (ht : ∀ᵐ ω ∂μ, |Y ω - g - ∑ i, L i * X i ω| ≤ ∑ i, W i * X i ω ^ 2) :
    |g| ≤ b + M*v := by
  have h₁ (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun ω => L i * X i ω) μ :=
    (hi i).const_mul _
  have h₂ (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun ω => W i * X i ω ^ 2) μ :=
    (hi' i).const_mul _
  have he := integral_mono_ae (((hy.sub (integrable_const g)).sub
    (integrable_finsetSum _ h₁)).abs) (integrable_finsetSum _ h₂) ht
  have e := (abs_integral_le_integral_abs).trans he
  have hsub : Integrable (fun ω => Y ω - g) μ := hy.sub (integrable_const g)
  simp only [Pi.sub_apply, integral_sub hsub (integrable_finsetSum _ h₁),
    integral_sub hy (integrable_const g), integral_finsetSum _ h₁, integral_finsetSum _ h₂,
    integral_const_mul,hx,mul_zero,sum_const_zero,sub_zero,integral_const,probReal_univ,
    one_smul] at e
  have k := (sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hv i) (hw i)))
  rw [← sum_mul] at k
  have q := e.trans (k.trans (mul_le_mul_of_nonneg_right hm hv'))
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp q).1,(abs_le.mp q).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2])

/-- In the interpolation, a hypothetical contact with the boundary
gives a strictly better bound and therefore cannot occur. -/
theorem interpolation {f : ℝ → ι → ℝ} {u : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (h₀ : ‖f 0‖ ≤ u)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ u → ‖f t‖ < u) :
    ‖f 1‖ < u := by
  by_contra! he
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hf.norm
    (show u ∈ Icc ‖f 0‖ ‖f 1‖ from ⟨h₀,he⟩)
  exact (h t ht e.le).ne e

theorem mean_bound {f : ℝ → ι → ℝ} {u c K R : ℝ} {H : ℝ → ι → ι → ℝ}
    {w : ι → ι → ℝ} (hc : 0 < c) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (hf : ContinuousOn f (Icc 0 1)) (h₀ : ‖f 0‖ ≤ u) (hu : 2*(R*K)/c < u)
    (hw : ∀ i, w i i = 0) (hv : ∀ i, ∑ j, exp (w i j)^2 ≤ R^2)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, Matrix.Lower (Matrix.conjugate (H t) (w i)) (c/2))
    (he : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ u → ∀ j, |Matrix.act (H t) (f t) j| ≤ K) :
    ‖f 1‖ < u := by
  apply interpolation hf h₀
  intro t ht ht'
  apply lt_of_le_of_lt _ hu
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  exact Matrix.bounded_forcing i (hw i) hc (hl t ht i) hk hr (he t ht ht') (hv i)

end KSVacuum.Cube
