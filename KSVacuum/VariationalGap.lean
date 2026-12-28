import KSVacuum.SpectralForm

/-!
# Variational gap without a choice of eigenbasis

Use the best lower form bound, then the best lower bound after
discarding one direction. The equality to the discrete spectral
gap is a theorem under the norm and energy expansion hypotheses.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Variational
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Q : H → ℝ} {a b : ℝ} {S : HeatSpectrum}

def first (Q : H → ℝ) := sSup {c : ℝ | ∀ v, c*‖v‖^2 ≤ Q v}

def second (Q : H → ℝ) :=
  sSup {c : ℝ | ∃ w, ∀ v, ⟪w,v⟫_ℂ = 0 → c*‖v‖^2 ≤ Q v}

def gap (Q : H → ℝ) := second Q - first Q

theorem levels (h : TwoLevels H a b) : first h.form = a ∧ second h.form = b := by
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨h.first,?_⟩
    rintro c (hc : ∀ v, c*‖v‖^2 ≤ h.form v)
    simpa [h.ground_energy,h.unit] using hc h.ground
  · apply IsGreatest.csSup_eq
    refine ⟨⟨h.ground,fun _ e => h.higher e⟩,?_⟩
    rintro c ⟨w,hw⟩
    obtain ⟨v,hv,he,ho⟩ := h.trial LinearMap.id w
    exact le_of_mul_le_mul_right ((hw v ho).trans he) hv

theorem spectrum (d : SpectralForm H Q S.level) :
    first Q = S.level 0 ∧ second Q = S.level 1 ∧ gap Q = S.gap := by
  obtain ⟨ha,hb⟩ := levels d.discrete
  exact ⟨ha,hb,congrArg₂ (·-·) hb ha⟩

variable {r t k e : ℝ}

theorem compare (u : TwoLevels H a b) (v : TwoLevels H r t) (hk : 0 ≤ k)
    (he : ∀ w, |v.form w - k*u.form w| ≤ e * ‖w‖^2) :
    |r-k*a| ≤ e ∧ |t-k*b| ≤ e := by
  constructor
  · apply abs_le.mpr
    have h₀ := (abs_le.mp (he u.ground)).2
    have h₁ := (abs_le.mp (he v.ground)).1
    have h₂ := mul_le_mul_of_nonneg_left (u.first v.ground) hk
    have h₃ := v.first u.ground
    simp only [u.ground_energy,v.ground_energy,u.unit,v.unit,one_pow,mul_one] at h₀ h₁ h₂ h₃
    constructor <;> linarith
  · apply abs_le.mpr
    constructor
    · obtain ⟨w,hw,hf,ho⟩ := v.trial LinearMap.id u.ground
      apply le_of_mul_le_mul_right _ hw
      linarith only [hf,(abs_le.mp (he w)).1,
        mul_le_mul_of_nonneg_left (u.higher (v := w) ho) hk]
    · obtain ⟨w,hw,hf,ho⟩ := u.trial LinearMap.id v.ground
      apply le_of_mul_le_mul_right _ hw
      linarith only [v.higher (v := w) ho,(abs_le.mp (he w)).2,mul_le_mul_of_nonneg_left hf hk]

end KSVacuum.Variational
