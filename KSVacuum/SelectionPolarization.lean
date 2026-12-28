import KSVacuum.MeasurementEffect

/-!
# Polarization estimate for binary measurements
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection

set_option maxRecDepth 8000

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x y : E} (D : Effect E)

def pair (x y : E) : ℝ :=
  (⟪x,D.op y⟫_ℂ).re + (⟪y,D.op x⟫_ℂ).re - (⟪x,y⟫_ℂ).re

theorem bound_pair (x y : E) : |pair D x y| ≤ (‖x‖^2+‖y‖^2)/2 := by
  have h : D.value (x+y)-D.value (x-y) =
      2 * ((⟪x,D.op y⟫_ℂ).re + (⟪y,D.op x⟫_ℂ).re) := by
    simp only [Effect.value,map_add,map_sub,inner_add_left,inner_sub_left,
      inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re]
    ring
  have a := D.range (x+y)
  have b := D.range (x-y)
  rw [norm_add_sq (𝕜 := ℂ)] at a
  rw [norm_sub_sq (𝕜 := ℂ)] at b
  change 0 ≤ _ ∧ _ ≤ ‖x‖^2 + 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 at a
  change 0 ≤ _ ∧ _ ≤ ‖x‖^2 - 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 at b
  unfold pair
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem pair_scale (a b : ℝ) (x y : E) :
    pair D ((a:ℂ) • x) ((b:ℂ) • y) = a*b*pair D x y := by
  simp only [pair,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  ring

theorem sharp_pair (x y : E) : |pair D x y| ≤ ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx,pair]
  by_cases hy : y = 0
  · simp [hy,pair]
  have h := bound_pair D ((‖y‖:ℂ) • x) ((‖x‖:ℂ) • y)
  rw [pair_scale,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖y‖ * ‖x‖),
    norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg (norm_nonneg _)] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖y‖ * ‖x‖)
  exact h.trans_eq (by ring)

theorem diff_unit (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    2 * |D.value x - D.value y| ≤ ‖x+y‖ * ‖x-y‖ := by
  have e : pair D (x+y) (x-y) = 2 * (D.value x - D.value y) := by
    have q : (⟪y,x⟫_ℂ).re = (⟪x,y⟫_ℂ).re := by
      rw [← inner_conj_symm]; rfl
    simp only [pair,Effect.value,map_add,map_sub,inner_add_left,inner_sub_left,
      inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re,
      inner_self_eq_norm_sq_to_K,hx,hy,q]
    ring
  simpa only [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] using sharp_pair D (x+y) (x-y)

theorem sharp_pure (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (D.value x - D.value y)^2 ≤ 1-‖⟪x,y⟫_ℂ‖^2 := by
  have c : ‖KSVacuum.phase ⟪x,y⟫_ℂ • x‖ = 1 := by rw [norm_smul,phase_unit,hx,one_mul]
  have h := pow_le_pow_left₀ (by positivity) (diff_unit D c hy) 2
  rw [D.scale,phase_unit,one_pow,one_mul,mul_pow,sq_abs,mul_pow,
    phase_distance hx hy,norm_add_sq (𝕜 := ℂ),inner_smul_left,phase_align,c,hy] at h
  linarith only [h]

theorem pure_effect (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |D.value x - D.value y| ≤ pureDistance x y := by
  rw [pureDistance,← Real.sqrt_sq_eq_abs,Real.sqrt_le_sqrt_iff
    (sub_nonneg.mpr (show ‖⟪x,y⟫_ℂ‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg _)
      ((norm_inner_le_norm _ _).trans_eq (by rw [hx,hy,one_mul]))))]
  exact sharp_pure D hx hy

end KSVacuum.Measurement.Selection
