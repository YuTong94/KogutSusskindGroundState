import KSVacuum.Refinement

/-!
# The two-time reduction of §6

This is a conditional reduction. Its hypotheses display the sampled
comparisons still needed from the regular-history calculation and the
analytic data needed from the heat kernels. In particular no continuous
trace comparison is an input.
-/

noncomputable section
open Real
namespace KSVacuum

/-- Two strengths at the same initial mesh, with a common scalar A.
The error e bounds the discrepancies of the sampled log traces. -/
structure Matched (S G : HeatSpectrum) (t δ A : ℝ) where
  physical : Rings t δ 1 (S.logZ t)
  reference : Rings t δ 1 (G.logZ t)
  e : ℝ
  full : |physical.L 0 - (t*A + reference.L 0)| ≤ e
  half : physical.half 0 ≤ t*A + reference.half 0 + e
  u : ℝ
  u_nonneg : 0 ≤ u
  envelope : reference.half 0 - G.logZ t ≤ u
  Cg : ℝ
  Cp : ℝ
  E : ℝ
  Cg_nonneg : 0 ≤ Cg
  Cp_nonneg : 0 ≤ Cp
  E_nonneg : 0 ≤ E
  gaussianGradient : ∀ j, reference.M j ≤ Cg * reference.P j
  physicalGradient : ∀ j, physical.L 0 - physical.L j ≤ 1 →
    physical.M j ≤ Cp * physical.P j + E

namespace Matched
variable {S G : HeatSpectrum} {t δ A : ℝ} (d : Matched S G t δ A)

def upperError := d.e + δ^2 * (2*d.Cg*d.u) / 12

def lowerError := d.e + Rings.physicalBudget t δ d.Cp (d.u + 2*d.e) d.E

theorem e_nonneg : 0 ≤ d.e := (abs_nonneg _).trans d.full

theorem initial_tilt (hd : 0 < δ) :
    d.physical.half 0 - d.physical.L 0 ≤ d.u + 2*d.e := by
  linarith [d.half, (abs_le.mp d.full).1, d.envelope, d.reference.lower hd 0]

theorem continuous_upper (ht : 0 < t) (hd : 0 < δ) :
    S.logZ t ≤ t*A + G.logZ t + d.upperError := by
  have e := d.reference.gaussian ht hd zero_lt_one d.Cg_nonneg d.u_nonneg
    d.envelope d.gaussianGradient
  unfold upperError
  linarith [d.physical.lower hd 0, (abs_le.mp d.full).2, e.2]

theorem continuous_lower (ht : 0 < t) (hd : 0 < δ)
    (hs : Rings.physicalBudget t δ d.Cp (d.u + 2*d.e) d.E ≤ 1) :
    t*A + G.logZ t - d.lowerError ≤ S.logZ t := by
  have hu := d.u_nonneg
  have he := d.e_nonneg
  have e := d.physical.physical ht hd d.Cp_nonneg (by positivity) d.E_nonneg
    (d.initial_tilt hd) d.physicalGradient hs
  unfold lowerError
  linarith [d.reference.lower hd 0, (abs_le.mp d.full).1, e.2]

theorem continuous_match (ht : 0 < t) (hd : 0 < δ) (hs : d.lowerError ≤ 1) :
    |S.logZ t - (t*A + G.logZ t)| ≤ max d.upperError d.lowerError := by
  have he := d.e_nonneg
  have hb : Rings.physicalBudget t δ d.Cp (d.u + 2*d.e) d.E ≤ 1 := by
    unfold lowerError at hs
    linarith
  rw [abs_le]
  constructor
  · linarith [d.continuous_lower ht hd hb, le_max_right d.upperError d.lowerError]
  · linarith [d.continuous_upper ht hd, le_max_left d.upperError d.lowerError]

theorem upperError_nonneg : 0 ≤ d.upperError := by
  have := d.e_nonneg
  have := d.Cg_nonneg
  have := d.u_nonneg
  unfold upperError
  positivity

/-- Asymmetric error budget. At time t only the upper comparison is used.
At 2t only the lower comparison is used. -/
theorem gap (d₂ : Matched S G (2*t) δ A) (ht : 0 < t) (hd : 0 < δ) {T : ℝ}
    (ht' : t ≤ T) (hg : G.Q t ≤ 11/10)
    (hs : 2*d.upperError + d₂.lowerError ≤ 3/20) :
    log 2 / T ≤ S.gap := by
  have hb : Rings.physicalBudget (2*t) δ d₂.Cp (d₂.u + 2*d₂.e) d₂.E ≤ 1 := by
    unfold lowerError at hs
    linarith [d.upperError_nonneg, d₂.e_nonneg]
  exact S.small_box_gap G ht ht' hg (d.continuous_upper ht hd)
    (d₂.continuous_lower (by positivity) hd hb) hs

end Matched
end KSVacuum
