import KSVacuum.NormalVariation

/-!
# Comparing normalized cell indicators with a positive wave
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal InnerProductSpace
namespace KSVacuum.Initialization

variable {ι : Type} [Fintype ι]

open Real
variable [DecidableEq ι] {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
  {l u : ℝ} (h : Range T l u)

variable {B : Set (EuclideanSpace ℝ ι)} {w δ : ℝ}

theorem Range.cell_integrable (hf : volume B ≠ ∞) : IntegrableOn h.amplitude B := by
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using lt_top_iff_ne_top.mpr hf⟩
  exact ((memLp_two_iff_integrable_sq h.continuous.aestronglyMeasurable).mpr
    h.square_integrable.integrableOn).integrable (by norm_num)

theorem Range.point_rms (hm : MeasurableSet B) (hf : volume B ≠ ∞)
    (hv : volume.real B * w^2 = 1)
    {x : EuclideanSpace ℝ ι} (hc : ∀ y ∈ B, (1-δ)*h.amplitude y ≤ h.amplitude x)
    (hd : δ ≤ 1) :
    (1-δ) * √((normal T).real B) * w ≤ h.amplitude x := by
  have hs := sub_nonneg.mpr hd
  have hi := setIntegral_mono_on (h.square_integrable.integrableOn.const_mul ((1-δ)^2))
    (integrableOn_const (C := h.amplitude x ^ 2) hf) hm (fun y hy => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hs (h.amplitude_pos _).le) (hc y hy) _)
  rw [integral_const_mul,← h.mass hm,setIntegral_const,smul_eq_mul] at hi
  apply le_of_sq_le_sq _ (h.amplitude_pos x).le
  rw [mul_pow,mul_pow,Real.sq_sqrt measureReal_nonneg]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans_eq (by
    rw [mul_right_comm,hv,one_mul])

theorem Range.rms (hm : MeasurableSet B) (hf : volume B ≠ ∞)
    (hw : 0 ≤ w) (hv : volume.real B * w^2 = 1)
    (hc : ∀ x ∈ B, ∀ y ∈ B, (1-δ)*h.amplitude y ≤ h.amplitude x)
    (hd : δ ≤ 1) :
    (1-δ) * (normal T).real B ≤ √((normal T).real B) * (w * ∫ x in B, h.amplitude x) := by
  have t := setIntegral_mono_on (integrableOn_const hf) (h.cell_integrable hf) hm
    (fun x hx => h.point_rms hm hf hv (hc x hx) hd)
  rw [setIntegral_const,smul_eq_mul] at t
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t hw)
    (Real.sqrt_nonneg _))
  calc
    _ = (1-δ) * ((normal T).real B) * (volume.real B*w^2) := by rw [hv,mul_one]
    _ = _ := by
      conv_lhs => rw [← Real.sq_sqrt (show 0 ≤ (normal T).real B from measureReal_nonneg)]
      ring

end KSVacuum.Initialization
