import KSVacuum.LogThreshold
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Relative Gaussian tails with no determinant estimate

Compare the density to its value at half the argument. The loss is
2^dimension. This is harmless at a power-law cutoff when the dimension
and the inverse stiffness (in units of x) are bounded by powers of R.
-/

noncomputable section
open Real MeasureTheory Set
namespace KSVacuum.Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : E → ℝ} {V : ℝ}

def density (Q : E → ℝ) (z : E) := exp (-Q z)

structure Quadratic (Q : E → ℝ) (V : ℝ) : Prop where
  continuous : Continuous Q
  pos : 0 < V
  lower : ∀ z, ‖z‖^2 ≤ V * Q z
  half : ∀ z, Q ((2:ℝ)⁻¹ • z) = Q z / 4

namespace Quadratic
variable (g : Quadratic Q V)
include g

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem nonneg (z : E) : 0 ≤ Q z :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (g.lower z)) g.pos

theorem integrable : Integrable (density Q) := by
  have hv := g.pos
  have h : Integrable (fun z : E => exp (-(V⁻¹)*‖z‖^2)) := by
    have e := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := ((V⁻¹:ℝ):ℂ)) (by simpa using inv_pos.mpr hv) 0 (0:E)).norm
    simpa [Complex.norm_exp,← Complex.ofReal_pow] using e
  apply h.mono' (by unfold density; exact g.continuous.neg.rexp.aestronglyMeasurable)
  filter_upwards with z
  rw [density,Real.norm_eq_abs,abs_exp,exp_le_exp,neg_mul,neg_le_neg_iff,inv_mul_eq_div,
    div_le_iff₀' hv]
  exact g.lower z

theorem mass_pos : 0 < ∫ z, density Q z := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := 0) g.continuous.neg.rexp
    g.integrable (fun _ => (exp_pos _).le)
  exact (exp_pos _).ne'

theorem outside {S : Set E} (hs : MeasurableSet S)
    {M : ℝ} (h : ∀ z ∈ S, 2 * (M + Module.finrank ℝ E * log 2) ≤ Q z) :
    (∫ z in S, density Q z) ≤ exp (-M) * ∫ z, density Q z := by
  let B := M + Module.finrank ℝ E * log 2
  have h₁ := g.integrable
  have h₂ := h₁.comp_smul (by norm_num : (2:ℝ)⁻¹ ≠ 0)
  rw [← integral_indicator hs]
  calc
    _ ≤ ∫ z, exp (-B) * density Q ((2:ℝ)⁻¹ • z) := by
      apply integral_mono (h₁.indicator hs) (h₂.const_mul _)
      intro z
      by_cases e : z ∈ S
      · rw [indicator_of_mem e]
        simp only [density]
        rw [← exp_add,g.half,exp_le_exp]
        unfold B
        linarith [h z e,g.nonneg z]
      · rw [indicator_of_notMem e]
        exact mul_nonneg (exp_pos _).le (exp_pos _).le
    _ = _ := by
      rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume (density Q)
        (by norm_num : (0:ℝ) ≤ 2), smul_eq_mul,← mul_assoc]
      congr 1
      rw [← exp_log (by norm_num : (0:ℝ) < 2)]
      rw [← exp_natCast_mul,← exp_add]
      unfold B
      ring_nf

theorem relative {M r : ℝ} (hr : 0 < r)
    (h : 2 * (M + Module.finrank ℝ E * log 2) * V ≤ r^2) :
    (1 - exp (-M)) * (∫ z, density Q z) ≤ ∫ z in Metric.ball (0:E) r, density Q z := by
  have hm : MeasurableSet (Metric.ball (0:E) r) := measurableSet_ball
  have ht := g.outside hm.compl (M := M)
  have e : (∫ z in (Metric.ball (0:E) r)ᶜ, density Q z) ≤ exp (-M) * ∫ z, density Q z := by
    apply ht
    intro z hz
    have hz' : r ≤ ‖z‖ := by simpa [Metric.mem_ball] using hz
    apply le_of_mul_le_mul_right _ g.pos
    rw [mul_comm (Q z)]
    exact h.trans ((pow_le_pow_left₀ hr.le hz' 2).trans (g.lower z))
  linarith only [e,integral_add_compl hm g.integrable]

end Quadratic
end KSVacuum.Weak
