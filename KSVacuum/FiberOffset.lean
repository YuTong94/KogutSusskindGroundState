import KSVacuum.FiberLedger

/-!
# Haar averaging produces a single small scalar correction for each chart
-/

noncomputable section
open MeasureTheory Real
open scoped Quaternion
namespace KSVacuum.Weak
open Haar Oscillator
open CircleLog (Rotation stack)

variable {N m L M n k : ℕ} {hm : 1 < m} {hn : 0 < N} {hl : 0 < L}
  {δ x A B C α a b r D z₀ I Y : ℝ} {p : ChartScale m} {q : Threshold}
  {R₀ : Plan L M}

namespace Conversion
variable (u : Conversion a B b D A x)

def shift (n : ℕ) (δ z₀ : ℝ) := (u.physical - u.microscopic - z₀)/(n*δ)

theorem offset (hc : u.Controlled z₀) (hk : 0 < k) (hk' : k ≤ 2)
    (ht : 0 < n) (hd : 0 < δ) (hf : Mesh.Fine m δ)
    (ha : 1/2 ≤ α) (hu : α ≤ 1)
    (f : GroupQ → ℝ) (hf₁ : AEStronglyMeasurable f probability)
    (hf₂ : ∀ g, 0 ≤ f g) (O : GroupQ → ℕ → Rotation (Fin 3))
    (h : ∀ g, amplitude hn hm (k*n) δ α g =
      exp (k*u.microscopic) * u.factor k (O g) * f g) :
    ∃ w : ℝ, |w| ≤ defect a B b D A x ∧
      exp (((k*n:ℕ):ℝ)*δ*u.shift n δ z₀ + gaussianLog hn hm (k*n) δ α) =
        exp (k*u.physical+w) * ∫ g, f g ∂probability := by
  obtain ⟨v,e⟩ := sampled (hn:=hn) (hm:=hm) hd hf ha hu (Nat.mul_pos hk ht)
  obtain ⟨p,w,hw,hw'⟩ := CircleLog.ratio v hf₁ hf₂ (fun g =>
    CircleLog.compared (hf₂ g) (CircleLog.stack_pos u.steps u.data hk (O g))
      (hc k hk hk' (O g)) (h g))
  refine ⟨w,hw,?_⟩
  have j : ((k*n:ℕ):ℝ)*δ*u.shift n δ z₀ =
      k*(u.physical-u.microscopic-z₀) := by
    rw [shift,Nat.cast_mul]
    field_simp
  rw [j,e,hw']
  convert exp_add (k*u.physical+w) (log (∫ g, f g ∂probability)) using 1
  · congr 1; ring
  rw [exp_log p]

end Conversion

theorem defect_small (a B b D A : ℝ) (p : ChartScale m) :
    small (fun x => defect a B b D A x ≤ p.remainder x/2) := by
  let U := CircleLog.loss b D * CircleLog.fee A (CircleLog.exponent a B b D)
  have hp := p.positive
  have h : 0 < 1-leftover := by unfold leftover; norm_num
  apply ((log_large 1).and (eventual_decay h U 0 (half_pos hp))).mono
  rintro x hx _ ⟨h₁,h₂⟩
  have hr := one_le_pow₀ (n:=p.k) ((le_max_left _ _).trans h₁)
  have j := mul_le_mul_of_nonneg_right h₂ (rpow_nonneg hx.le leftover)
  rw [pow_zero,mul_one,mul_assoc,← rpow_add hx,sub_add_cancel,rpow_one] at j
  apply j.trans
  unfold ChartScale.remainder
  linarith only [mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le hr)
    (rpow_nonneg hx.le leftover)]

end KSVacuum.Weak
