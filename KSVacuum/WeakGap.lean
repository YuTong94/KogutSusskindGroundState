import KSVacuum.WeakData

/-!
# Weak boxes with many lattice sites

The same admissible time mesh is used at the two lengths. The threshold
and the permitted mesh size depend only on fixed constants. No uniform
trace or continuous-trace comparison is a hypothesis.
-/

noncomputable section
open Real
namespace KSVacuum.Weak
open Oscillator

variable {N m : ℕ} {hm : 1 < m} {hn : 0 < N}
  {x t δ A C : ℝ} {S G : HeatSpectrum} {q : Threshold} {p : Parameters}

def gapBound (q : Threshold) := log 2 / (q.T+1)

theorem positive (q : Threshold) : 0 < gapBound q :=
  div_pos (log_pos (by norm_num)) (by linarith [q.pos])

theorem rounded_bounds (hC : 0 ≤ C) (hd : 0 < δ) (hs : δ ≤ meshCap q m C) :
    1 ≤ q.rounded δ ∧ q.rounded δ ≤ q.T+1 := by
  obtain ⟨hl,hu⟩ := q.time_bounds hd
  exact ⟨q.pos.trans hl, by linarith [(small_budget hC hd hs).1]⟩

theorem gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hm' : 36 ≤ m) (hx : 0 < x) (hc : Control m p x)
    (hd : 0 < δ) (hs : δ ≤ meshCap q m (gradientCost m))
    (hG : Reference E hn (Plan.manuscript m hm N).2 1 G)
    (h : Inputs m hm hn S G x (q.rounded δ) δ A p)
    (k : Inputs m hm hn S G x (2*q.rounded δ) δ A p) :
    gapBound q ≤ S.gap := by
  let C := gradientCost m
  have hC : 0 ≤ C := gradientCost_nonneg m
  obtain ⟨h₁,h₂⟩ := rounded_bounds hC hd hs
  have he := reference_ground hG
  let d := h.toMatched q hm' hx hc h₁ (by linarith) he
  let d₂ := k.toMatched q hm' hx hc (by linarith) (by linarith) he
  apply d.gap d₂ (zero_lt_one.trans_le h₁) hd h₂ (q.small hd hG)
  change 2*(1/100 + δ^2*(2*(64*(m:ℝ))*logCost q m)/12) +
    (1/100 + Rings.physicalBudget (2*q.rounded δ) δ C (logCost q m + 2*(1/100)) 1) ≤ 3/20
  have e := (small_budget hC hd hs).2
  unfold budget at e
  unfold Rings.physicalBudget
  linarith only [e,mul_le_mul_of_nonneg_left h₂ (sq_nonneg δ)]

/-- If b is the last spacing at or below x/R² then the sampled mesh
c b/x meets the quantitative budget once R is large enough. -/
theorem spacing {b c R : ℝ} (hx : 0 < x) (hc : 0 < c) (hr : 0 < R)
    (hb : 0 < b) (h : b ≤ x/R^2) (hk : c ≤ meshCap q m C * R^2) :
    0 < c*b/x ∧ c*b/x ≤ meshCap q m C := by
  refine ⟨by positivity, ?_⟩
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le) hx.le).trans
  rw [show c*(x/R^2)/x = c/R^2 by field_simp]
  exact (div_le_iff₀ (by positivity)).mpr hk

theorem spacing_threshold {c : ℝ} (q : Threshold) (m : ℕ) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      0 < log (1/x) ∧ c ≤ meshCap q m C * log (1/x)^2 := by
  let R := sqrt (c / meshCap q m C)
  have hp := meshCap_pos q m hC
  have hr : 0 < R := sqrt_pos.mpr (by positivity)
  refine ⟨exp (-R),exp_pos _,exp_lt_one_iff.mpr (by linarith),?_⟩
  intro x hx hx'
  have h : R ≤ log (1/x) := by
    rw [one_div,log_inv]
    have e := log_le_log hx hx'
    rw [log_exp] at e
    linarith
  refine ⟨hr.trans_le h, ?_⟩
  have e := pow_le_pow_left₀ hr.le h 2
  rw [show R^2 = c / meshCap q m C from sq_sqrt (by positivity)] at e
  exact (div_le_iff₀' hp).mp e

end KSVacuum.Weak
