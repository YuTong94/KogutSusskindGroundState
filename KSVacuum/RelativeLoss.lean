import KSVacuum.TraceRatio
import KSVacuum.WeakSchedule

/-!
# Uniform relative losses on the original grid

The failed-history bound may include a factor of order R⁶. The
winding cutoff uses the actual mesh, of order at least R⁻². The
two error estimates are relative to the same pinned integral.
-/

noncomputable section
open MeasureTheory Real
namespace KSVacuum.Weak
open Scales

variable {x A B c d b δ : ℝ}

def lossExponent := log 2000

theorem loss_pos : 0 < lossExponent := log_pos (by norm_num)

theorem loss_exact : exp (-lossExponent) = 1/2000 := by
  rw [lossExponent,exp_neg,exp_log (by norm_num),one_div]

structure LossReady (A B c d x : ℝ) : Prop where
  ge : 1 ≤ R x
  bad : A * R x^6 * tail c x ≤ exp (-(lossExponent + B * R x^7))
  wind : (lossExponent + B * R x^7) * R x^2 ≤ d * x^(-Scales.q)

theorem loss_ready (ha : 0 ≤ A) (B : ℝ) (hc : 0 < c) (hd : 0 < d) :
    small (LossReady A B c d) := by
  have e := eventual_tail hc lossExponent (A+B) 7
  have f := eventual_tail hd 0 (lossExponent+B) 9
  apply ((log_large 1).and (e.and f)).mono
  rintro x _ _ ⟨hr,h,k⟩
  have hR : 1 ≤ R x := by simpa using hr
  refine ⟨hR,?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp (A*R x^6)))
      (show 0 ≤ tail c x from (exp_pos _).le))
    rw [tail,← exp_add,exp_le_exp]
    linarith only [h,mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (by decide : 6 ≤ 7)) ha]
  · linarith only [k,mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (by decide : 2 ≤ 9)) loss_pos.le]

namespace LossReady

theorem discard_le (e : LossReady A B c d x) (hx : 0 < x) (hδ : d ≤ δ*R x^2) :
    tail δ x ≤ exp (-(lossExponent+B*R x^7)) := by
  rw [tail,exp_le_exp,neg_mul,neg_le_neg_iff]
  have := e.ge
  apply le_of_mul_le_mul_right _ (by positivity : 0 < R x^2)
  linarith only [e.wind,mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ x^(-Scales.q))]

theorem failure_le (e : LossReady A B c d x) (hb : 0 < b)
    (ha : 0 ≤ A) (hc : 0 < c) (h : b ≤ x) :
    A * R x^6 * tail c b ≤ exp (-(lossExponent+B*R x^7)) :=
  (mul_le_mul_of_nonneg_left (tail_mono hc hb h) (by positivity)).trans e.bad

end LossReady

theorem mesh_lower {m N L : ℕ} {hm : 1 < m} (g : GridAt m hm N x b L)
    (hx : 0 < x) {c₀ : ℝ} (hc : 0 < c₀) : c₀/m ≤ c₀*b/x * R x^2 := by
  field_simp
  linarith only [g.lower]

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsFiniteMeasure μ] {w : Ω → ℝ} {D K U L : ℝ}
  (a : Localization ι μ w x D K U L)

theorem ratio_nonneg (hD : 0 ≤ D) (hK : 0 ≤ K) : 0 ≤ ratioCost D K := by
  unfold ratioCost
  positivity

include a in
theorem localized (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 ≤ A) (hc : 0 < c)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hb : 0 < b) (h : b ≤ x) (hδ : d ≤ δ*R x^2)
    (e : LossReady A (ratioCost D K) c d x)
    (hf : μ.real a.goodᶜ ≤ exp U * (A*R x^6 * tail c b))
    {S : Set Ω} (hs : MeasurableSet S) (hS : ∀ z ∈ a.good, z ∉ S → w z ≤ tail δ x) :
    U - ratioCost D K * R x^7 ≤ L ∧
      (1-1/1000)*exp L ≤ ∫ z in a.good ∩ S, w z ∂μ := by
  let J := ratioCost D K * R x^7
  let p := exp (-(lossExponent+J))
  have hj : 0 ≤ J := mul_nonneg (ratio_nonneg hD hK) (pow_nonneg (zero_le_one.trans e.ge) _)
  have hp : p ≤ 1/2000 := (exp_le_exp.mpr (by linarith :
    -(lossExponent+J) ≤ -lossExponent)).trans_eq loss_exact
  have h₁ : μ.real a.goodᶜ ≤ exp U * p :=
    hf.trans (mul_le_mul_of_nonneg_left (e.failure_le hb ha hc h) (exp_pos _).le)
  have h₂ : U - J ≤ L := a.ratio hx hx' e.ge (h₁.trans
    (by linarith [mul_le_mul_of_nonneg_left hp (exp_pos U).le,exp_pos U]))
  have h₃ : exp U * p ≤ exp L * (1/2000) := by
    unfold p
    rw [← loss_exact,← exp_add,← exp_add,exp_le_exp]
    linarith only [h₂]
  have h₄ := a.kept hs (show 0 ≤ p from (exp_pos _).le) h₁
    (fun z hg hn => (hS z hg hn).trans (e.discard_le hx hδ))
  exact ⟨h₂,by linarith only [h₃,h₄]⟩

end KSVacuum.Weak
