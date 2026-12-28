import KSVacuum.RelativeLoss
import KSVacuum.TerminalGaussian

/-!
# Comparing the two chart integrals

Quantify all the losses before taking logarithms. The lower estimates
only require control on a smaller Euclidean ball. Upper estimates use
the entire accepted domain, and zero density elsewhere.
-/

noncomputable section
open MeasureTheory Real
namespace KSVacuum.Weak

def tolerance : ℝ := 1/1000

theorem compare_exp {L Y I : ℝ} (a : (1-tolerance)*exp L ≤ I) (b : I ≤ exp L)
    (c : (1-tolerance)*exp (-tolerance)*exp Y ≤ I) (d : I ≤ exp tolerance*exp Y) :
    |L - Y| ≤ 1/100 := by
  have e : (1:ℝ) ≤ (1-tolerance)*exp (1/100-tolerance) := by
    have h := add_one_le_exp (1/100-tolerance)
    unfold tolerance at *
    linarith
  have h₁ : L ≤ Y+1/100 := by
    apply exp_le_exp.mp
    apply le_of_mul_le_mul_left _ (show 0 < 1-tolerance by unfold tolerance; norm_num)
    apply (a.trans d).trans
    have h := le_mul_of_one_le_left (exp_pos (tolerance+Y)).le e
    rw [← exp_add]
    convert h using 1
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  have h₂ : Y ≤ L+1/100 := by
    apply exp_le_exp.mp
    calc
      _ ≤ (1-tolerance) * exp (1/100-tolerance) * exp Y := le_mul_of_one_le_left (exp_pos _).le e
      _ = (1-tolerance) * exp (-tolerance) * exp Y * exp (1/100) := by
        rw [sub_eq_add_neg (1/100) tolerance,exp_add]; ring
      _ ≤ exp L * exp (1/100) := mul_le_mul_of_nonneg_right (c.trans b) (exp_pos _).le
      _ = exp (L+1/100) := (exp_add ..).symm
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {x : ℝ}

structure Chart (Q f : E → ℝ) (x : ℝ) : Prop where
  measurable : AEStronglyMeasurable f
  nonneg : 0 ≤ f
  upper : ∀ z, f z ≤ exp tolerance * density Q z
  inner : ∀ z ∈ Metric.ball 0 (x^ρ), exp (-tolerance) * density Q z ≤ f z

namespace Chart
variable {Q f : E → ℝ} (h : Chart Q f x)
include h

theorem integrable (hq : Integrable (density Q)) : Integrable f := by
  apply (hq.const_mul (exp tolerance)).mono' h.measurable
  filter_upwards with z
  rw [norm_of_nonneg (h.nonneg z)]
  exact h.upper z

theorem integral_bounds (hq : Integrable (density Q))
    (ht : (1-exp (-lossExponent)) * (∫ z, density Q z) ≤
      ∫ z in Metric.ball 0 (x^ρ), density Q z) :
    (1-tolerance)*exp (-tolerance)*(∫ z, density Q z) ≤ (∫ z, f z) ∧
      (∫ z, f z) ≤ exp tolerance*(∫ z, density Q z) := by
  have hi := h.integrable hq
  refine ⟨?_,?_⟩
  · apply le_trans _ (setIntegral_le_integral (s := Metric.ball (0:E) (x^ρ)) hi
      (Filter.Eventually.of_forall h.nonneg))
    have hg : 0 ≤ ∫ z, density Q z := integral_nonneg fun _ => (exp_pos _).le
    have e := (mul_le_mul_of_nonneg_right (show 1-tolerance ≤ 1-exp (-lossExponent) by
      rw [loss_exact,tolerance]; norm_num) hg).trans ht
    rw [mul_comm (1-tolerance),mul_assoc]
    apply (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hq.const_mul _).integrableOn hi.integrableOn
      measurableSet_ball h.inner
  · rw [← integral_const_mul]
    exact integral_mono hi (hq.const_mul _) h.upper

end Chart
end KSVacuum.Weak
