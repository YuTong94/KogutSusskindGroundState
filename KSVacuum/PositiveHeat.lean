import KSVacuum.CompactGap

/-!
# Strict positivity of the kernel excludes a degenerate bottom

This argument is on real L². The first two orthogonal modes are
available from the heat identification. No sign of either eigenvector
is prescribed.
-/

noncomputable section
open MeasureTheory Real Filter
namespace KSVacuum.Transfer
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : HeatSpectrum} {x t : ℝ}

theorem positive_pair {f g : Space μ} (hf : 0 ≤ f) (hn : f ≠ 0)
    (hg : ∀ᵐ a ∂μ, 0 < g a) : 0 < inner ℝ f g := by
  have hp := (Lp.coeFn_nonneg f).mpr hf
  have he : 0 ≤ᵐ[μ] (fun a => inner ℝ (f a) (g a)) := by
    filter_upwards [hp,hg] with a h k
    rw [Pi.zero_apply,Real.inner_apply]
    exact mul_nonneg h k.le
  rw [L2.inner_def]
  apply lt_of_le_of_ne (integral_nonneg_of_ae he)
  intro hz
  have h := (integral_eq_zero_iff_of_nonneg_ae he (L2.integrable_inner f g)).mp hz.symm
  apply hn
  apply Lp.ext
  filter_upwards [h,hg,Lp.coeFn_zero ℝ 2 μ] with a ha h₁ h₂
  rw [Real.inner_apply,Pi.zero_apply] at ha
  rw [h₂,Pi.zero_apply]
  exact (mul_eq_zero.mp ha).resolve_right h₁.ne'

def Rows.Strict (r : Rows μ) : Prop := ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, 0 < r.full a b

theorem Rows.improving (r : Rows μ) (h : r.Strict) {f g : Space μ}
    (hf : 0 ≤ f) (hn : f ≠ 0) (hg : 0 ≤ g) (ho : g ≠ 0) :
    0 < inner ℝ f (r.K g) := by
  apply positive_pair hf hn
  filter_upwards [h,r.action g] with a ha hk
  rw [hk,real_inner_comm]
  exact positive_pair hg ho ha

theorem Slab.simple {r : Rows μ} (h : Slab r S x t) (hp : r.Strict) : 0 < S.gap := by
  obtain ⟨u,v,hu,hv,ho,he,hf⟩ := h.modes
  apply lt_of_le_of_ne S.gap_nonneg
  intro hz
  rw [← hz,zero_div,mul_zero,exp_zero,one_smul] at hf
  obtain ⟨f,hn,h₁,h₂,h₃⟩ := balanced_test hu hv ho he (show r.K v = (1:ℝ) • v by
    simpa using hf) le_rfl
  have e : 1 ≤ inner ℝ f⁺ (r.K f⁺) - inner ℝ f⁻ (r.K f⁺) -
      (inner ℝ f⁺ (r.K f⁻) - inner ℝ f⁻ (r.K f⁻)) := by
    simpa only [map_sub,inner_sub_left,inner_sub_right] using
      (show 1 ≤ inner ℝ (f⁺ - f⁻) (r.K (f⁺ - f⁻)) by rwa [posPart_sub_negPart])
  have k : inner ℝ f⁺ (r.K f⁺) + inner ℝ f⁻ (r.K f⁺) +
      (inner ℝ f⁺ (r.K f⁻) + inner ℝ f⁻ (r.K f⁻)) ≤ 1 := by
    have w : ‖f⁺ + f⁻‖ = 1 := by rw [posPart_add_negPart,norm_abs_eq_norm,hn]
    have a := (le_abs_self _).trans (abs_real_inner_le_norm (f⁺ + f⁻) (r.K (f⁺ + f⁻)))
    have b := r.K.le_of_opNorm_le h.contraction (f⁺ + f⁻)
    rw [w,one_mul] at a b
    simpa only [map_add,inner_add_left,inner_add_right] using a.trans b
  have h₄ : f⁺ ≠ 0 := by intro hc; rw [hc,norm_zero] at h₁; norm_num at h₁
  have h₅ : f⁻ ≠ 0 := by intro hc; rw [hc,norm_zero] at h₂; norm_num at h₂
  linarith [r.improving hp (posPart_nonneg f) h₄ (negPart_nonneg f) h₅,
    r.improving hp (negPart_nonneg f) h₅ (posPart_nonneg f) h₄]

end KSVacuum.Transfer
