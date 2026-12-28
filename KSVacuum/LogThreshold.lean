import KSVacuum.ScaleLoss

/-!
# Uniform logarithmic thresholds at the weak endpoint

All constants are independent of the lattice count. We keep a separate
threshold for each comparison, so that the quantifiers can be combined
by taking minima without choosing a numerical cutoff.
-/

noncomputable section
open Real
namespace KSVacuum.Weak

def small (P : ℝ → Prop) : Prop :=
  ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ → P x

theorem small.and {P Q} (hp : small P) (hq : small Q) :
    small (fun x => P x ∧ Q x) := by
  obtain ⟨a,ha,h₁,p⟩ := hp
  obtain ⟨b,hb,_,q⟩ := hq
  exact ⟨min a b,lt_min ha hb,(min_le_left _ _).trans_lt h₁,
    fun x hx e => ⟨p x hx (le_min_iff.mp e).1,q x hx (le_min_iff.mp e).2⟩⟩

theorem small.mono {P Q} (hp : small P)
    (h : ∀ x, 0 < x → x < 1 → P x → Q x) : small Q := by
  obtain ⟨a,ha,h₁,p⟩ := hp
  exact ⟨a,ha,h₁,fun x hx e => h x hx (e.trans_lt h₁) (p x hx e)⟩

def R (x : ℝ) := log (1/x)

theorem log_large (A : ℝ) : small (fun x => max 1 A ≤ R x) := by
  let B := max 1 A
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨exp (-B),exp_pos _,exp_lt_one_iff.mpr (by linarith),?_⟩
  intro x hx hx'
  change B ≤ R x
  rw [R,one_div,log_inv]
  have e := log_le_log hx hx'
  rw [log_exp] at e
  linarith

theorem eventual_power {c : ℝ} (hc : 0 < c) (D : ℝ) (k : ℕ) :
    small (fun x => D * R x ^ k ≤ x ^ (-c)) := by
  let F := (Nat.factorial (k+1) : ℝ)
  have hf : 0 < F := by unfold F; positivity
  apply (log_large (D*F/c^(k+1))).mono
  intro x hx _ h
  have hR : 0 ≤ R x := by linarith [le_max_left 1 (D*F/c^(k+1))]
  have hD := (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans h)
  rw [rpow_def_of_pos hx, show log x * -c = c * R x by rw [R,one_div,log_inv]; ring]
  apply le_trans _ (pow_div_factorial_le_exp (c * R x) (by positivity) (k+1))
  apply (le_div_iff₀ hf).mpr
  rw [mul_pow,pow_succ (R x)]
  convert mul_le_mul_of_nonneg_right hD (pow_nonneg hR k) using 1 <;> ring

theorem eventual_decay {c : ℝ} (hc : 0 < c) (D : ℝ) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    small (fun x => D * R x ^ k * x ^ c ≤ ε) := by
  apply (eventual_power hc (D/ε) k).mono
  intro x hx _ h
  rw [rpow_neg hx.le, div_mul_eq_mul_div] at h
  rw [div_le_iff₀ he,inv_mul_eq_div, le_div_iff₀' (by positivity)] at h
  rwa [mul_comm]

theorem eventual_tail {c : ℝ} (hc : 0 < c) (D K : ℝ) (k : ℕ) :
    small (fun x => D + K * R x ^ k ≤ c * x ^ (-Scales.q)) := by
  have hq : 0 < Scales.q := by unfold Scales.q; norm_num
  apply ((log_large 0).and (eventual_power hq ((|D|+K)/c) k)).mono
  rintro x _ _ ⟨h,h'⟩
  have hr : 1 ≤ R x ^ k := one_le_pow₀ ((le_max_left _ _).trans h)
  rw [div_mul_eq_mul_div,div_le_iff₀' hc] at h'
  exact le_trans (by nlinarith [le_abs_self D,abs_nonneg D]) h'

end KSVacuum.Weak
