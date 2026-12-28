import KSVacuum.GaussianStack

/-!
# Absorbing a uniform image error after integrating over the closure
-/

noncomputable section
open Real MeasureTheory
namespace KSVacuum.CircleLog
open Weak Haar Oscillator

variable {x A d α M a b S D B C L : ℝ} {i n k : ℕ}
variable {J : Type} [Fintype J] [DecidableEq J]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

theorem ratio (z : 0 < ∫ t, g t ∂μ)
    (hf : AEStronglyMeasurable f μ) (hp : ∀ t, 0 ≤ f t)
    (e : ∀ t, exp (B-D) * f t ≤ g t ∧ g t ≤ exp (B+D) * f t) :
    0 < (∫ t, f t ∂μ) ∧ ∃ w : ℝ, |w| ≤ D ∧ log (∫ t, g t ∂μ) = B+w+log (∫ t, f t ∂μ) := by
  have hg : Integrable g μ := by
    by_contra h
    rw [integral_undef h] at z
    exact lt_irrefl _ z
  have h : Integrable f μ := by
    refine (hg.const_mul (exp (B-D))⁻¹).mono' hf (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_of_nonneg (hp t),inv_mul_eq_div,le_div_iff₀' (exp_pos _)]
    exact (e t).1
  have l := integral_mono (h.const_mul (exp (B-D))) hg (fun t => (e t).1)
  have r := integral_mono hg (h.const_mul (exp (B+D))) (fun t => (e t).2)
  rw [integral_const_mul] at l r
  have p := pos_of_mul_pos_right (z.trans_le r) (exp_pos _).le
  have u := log_le_log (mul_pos (exp_pos _) p) l
  have v := log_le_log z r
  rw [log_mul (exp_pos _).ne' p.ne', log_exp] at u v
  refine ⟨p,log (∫ t, g t ∂μ) - B - log (∫ t, f t ∂μ),abs_le.mpr ⟨?_,?_⟩,?_⟩ <;> linarith

theorem compared (hp : 0 ≤ S) (hv : 0 < A)
    (ha : |log A - L| ≤ D) (h : B = exp C * A * S) :
    exp ((C+L)-D) * S ≤ B ∧ B ≤ exp ((C+L)+D) * S := by
  rw [h,show C+L-D = C+(L-D) by ring,add_assoc C L D,exp_add,exp_add]
  have w := abs_le.mp ha
  have l : exp (L-D) ≤ A := (le_log_iff_exp_le hv).mp (by linarith)
  have r : A ≤ exp (L+D) := (log_le_iff_le_exp hv).mp (by linarith)
  constructor <;> gcongr

end KSVacuum.CircleLog
