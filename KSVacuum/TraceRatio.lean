import KSVacuum.HaarBox

/-!
# The sampled lower ratio and the relative cost of discarding histories

The scalar C may grow arbitrarily fast. Only its equality between the
regular unpinned and pinned integrals at one length is used. The two
different time lengths need not have equal C for this argument.
-/

noncomputable section
open Real MeasureTheory Set
namespace KSVacuum.Weak
open Haar

def ratioCost (D K : ℝ) := 1 + 2*K + 20*D

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsFiniteMeasure μ] {w : Ω → ℝ} {x D K U L : ℝ}

structure Localization (ι : Type*) [Fintype ι] (μ : Measure Ω) (w : Ω → ℝ)
    (x D K U L : ℝ) where
  good : Set Ω
  measurable : MeasurableSet good
  base : μ.real univ = exp U
  weight : ∀ z, 0 ≤ w z ∧ w z ≤ 1
  integrable : Integrable w μ
  trace : (∫ z, w z ∂μ) = exp L
  count : (Fintype.card ι:ℝ) ≤ D * R x^6
  C : ℝ
  f : (ι → GroupQ) → ℝ
  g : (ι → GroupQ) → ℝ
  regular_base : μ.real good = exp C * ∫ y, f y ∂product probability ι
  regular_pin : (∫ z in good, w z ∂μ) = exp C * ∫ y, g y ∂product probability ι
  int_base : Integrable f (product probability ι)
  int_pin : Integrable g (product probability ι)
  positive : 0 ≤ g
  upper : ∀ y, f y ≤ exp (K*R x^7)
  lower : ∀ y ∈ box ι x, exp (-K*R x^7) ≤ g y

namespace Localization
variable (a : Localization ι μ w x D K U L)
include a

theorem base_upper (h : μ.real a.goodᶜ ≤ exp U / 2) : U ≤ a.C + K*R x^7 + 1 := by
  have k : (∫ y, a.f y ∂product probability ι) ≤ exp (K*R x^7) := by
    simpa using integral_mono a.int_base (integrable_const (exp (K*R x^7))) a.upper
  have e : μ.real a.good ≤ exp (a.C + K*R x^7) := by
    rw [a.regular_base,exp_add]
    exact mul_le_mul_of_nonneg_left k (exp_pos _).le
  have d := measureReal_add_measureReal_compl (μ := μ) a.measurable
  rw [a.base] at d
  apply exp_le_exp.mp
  rw [exp_add]
  linarith only [d,h,e,mul_le_mul_of_nonneg_left (add_one_le_exp 1)
    (exp_pos (a.C + K*R x^7)).le]

omit [IsFiniteMeasure μ] in
theorem pin_lower (hx : 0 < x) (hx' : x ≤ 1) (hr : 1 ≤ R x) :
    a.C - (20*D + K)*R x^7 ≤ L := by
  have h := integral_lower hx hx' hr a.count a.int_pin a.positive a.lower
  have e := setIntegral_le_integral (s := a.good) a.integrable
    (Filter.Eventually.of_forall fun z => (a.weight z).1)
  rw [a.trace,a.regular_pin] at e
  apply exp_le_exp.mp
  rw [sub_eq_add_neg,exp_add,← neg_mul]
  exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans e

theorem ratio (hx : 0 < x) (hx' : x ≤ 1) (hr : 1 ≤ R x)
    (h : μ.real a.goodᶜ ≤ exp U / 2) : U - ratioCost D K * R x^7 ≤ L := by
  unfold ratioCost
  linarith only [a.base_upper h,a.pin_lower hx hx' hr,one_le_pow₀ hr (n := 7)]

theorem kept {S : Set Ω} (hs : MeasurableSet S) {p d : ℝ} (hd : 0 ≤ d)
    (h : μ.real a.goodᶜ ≤ exp U * p) (hS : ∀ z ∈ a.good, z ∉ S → w z ≤ d) :
    exp L - exp U * (p+d) ≤ ∫ z in a.good ∩ S, w z ∂μ := by
  have k := integral_add_compl (a.measurable.inter hs) a.integrable
  rw [a.trace] at k
  have e : (∫ z in (a.good ∩ S)ᶜ, w z ∂μ) ≤ exp U * (p+d) := by
    rw [← integral_indicator (a.measurable.inter hs).compl]
    have hi := (integrable_const (μ := μ) (1:ℝ)).indicator a.measurable.compl
    calc
      _ ≤ ∫ z, (a.goodᶜ.indicator (fun _ => (1:ℝ)) z + d) ∂μ := by
        refine integral_mono (a.integrable.indicator (a.measurable.inter hs).compl)
          (hi.add (integrable_const d)) ?_
        intro z
        dsimp only
        by_cases hg : z ∈ a.good
        · rw [indicator_of_notMem (notMem_compl_iff.mpr hg),zero_add]
          by_cases hz : z ∈ S
          · rw [indicator_of_notMem (notMem_compl_iff.mpr (show z ∈ a.good ∩ S from ⟨hg,hz⟩))]
            exact hd
          · rw [indicator_of_mem (show z ∈ (a.good ∩ S)ᶜ from fun e => hz e.2)]
            exact hS z hg hz
        · rw [indicator_of_mem (mem_compl hg),indicator_of_mem
            (show z ∈ (a.good ∩ S)ᶜ from fun e => hg e.1)]
          linarith [(a.weight z).2]
      _ ≤ _ := by
        rw [integral_add hi (integrable_const d),integral_indicator_const _ a.measurable.compl,
          integral_const,smul_eq_mul,smul_eq_mul,a.base]
        linarith
  linarith only [k,e]

end Localization
end KSVacuum.Weak
