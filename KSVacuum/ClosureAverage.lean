import KSVacuum.ChartComparison

/-!
# Integration over the temporal closure

A common normalization C is allowed to depend on the underlying grid.
All closure angles are integrated against one Haar probability.
-/

noncomputable section
open MeasureTheory Real Set
namespace KSVacuum.Weak
open Haar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {x I L Y : ℝ}

def restricted (S : Set E) (H : E → ℝ) := S.indicator (density H)

theorem chart_of_error {Q H : E → ℝ} {S : Set E} (hs : MeasurableSet S)
    (hm : Measurable H) (ha : Metric.ball 0 (x^ρ) ⊆ S)
    (he : ∀ z ∈ S, |H z-Q z| ≤ tolerance) : Chart Q (restricted S H) x := by
  refine ⟨(hm.neg.exp.aestronglyMeasurable.indicator hs),?_,?_,?_⟩
  · intro z
    by_cases h : z ∈ S
    · rw [restricted,indicator_of_mem h]
      exact (exp_pos _).le
    · rw [restricted,indicator_of_notMem h]
      exact le_rfl
  · intro z
    by_cases h : z ∈ S
    · rw [restricted,indicator_of_mem h,density,density,← exp_add,exp_le_exp]
      linarith [(abs_le.mp (he z h)).1]
    · rw [restricted,indicator_of_notMem h]
      exact mul_nonneg (exp_pos _).le (exp_pos _).le
  · intro z hz
    rw [restricted,indicator_of_mem (ha hz),density,density,← exp_add,exp_le_exp]
    linarith [(abs_le.mp (he z (ha hz))).2]

def average (F : GroupQ → E → ℝ) := ∫ g, ∫ z, F g z ∂volume ∂probability

theorem averaged {Q f : GroupQ → E → ℝ} {C : ℝ}
    (a : (1-tolerance)*exp L ≤ I) (b : I ≤ exp L)
    (hf : I = exp C * average f) (hg : exp Y = exp C * average (density ∘ Q))
    (h : ∀ g, Chart (Q g) (f g) x)
    (hq : ∀ g, Integrable (density (Q g)))
    (ht : ∀ g, (1-exp (-lossExponent)) * (∫ z, density (Q g) z) ≤
      ∫ z in Metric.ball 0 (x^ρ), density (Q g) z) :
    |L - Y| ≤ 1/100 := by
  have hi : 0 < I := lt_of_lt_of_le (mul_pos (by unfold tolerance; norm_num) (exp_pos _)) a
  have hiF : Integrable (fun g => ∫ z, f g z) probability := by
    by_contra e
    unfold average at hf
    rw [integral_undef e,mul_zero] at hf
    exact hi.ne' hf
  have hiQ : Integrable (fun g => ∫ z, density (Q g) z) probability := by
    by_contra e
    unfold average at hg
    simp only [Function.comp_apply] at hg
    rw [integral_undef e,mul_zero] at hg
    exact (exp_pos _).ne' hg
  have e (g) := (h g).integral_bounds (hq g) (ht g)
  apply compare_exp a b
  · rw [hf,hg,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold average
    rw [← integral_const_mul]
    exact integral_mono (hiQ.const_mul _) hiF (fun g => (e g).1)
  · rw [hf,hg,mul_left_comm (exp tolerance)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold average
    rw [← integral_const_mul]
    exact integral_mono hiF (hiQ.const_mul _) (fun g => (e g).2)

end KSVacuum.Weak
