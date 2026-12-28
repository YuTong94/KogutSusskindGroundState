import KSVacuum.CompactGap

/-!
# Recover a bound for the slab error from the total mass

The event that both slabs pass has probability equal to the normalized
squared norm of J. Positivity makes this enough to control the mixed
inner product, without any independence assumption on failures.
-/

noncomputable section
open MeasureTheory Filter Real Set
namespace KSVacuum.Transfer
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Rows
variable (r : Rows μ)

theorem total : r.joint univ univ = ∫ x, ‖r.full x‖^2 ∂μ := by
  simp only [joint, setIntegral_univ]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

theorem mass_loss : r.failureMass ≤ r.joint univ univ - r.marginal univ := by
  rw [r.total, marginal, setIntegral_univ, ← integral_sub r.fullL2.norm.integrable_sq
    r.goodL2.norm.integrable_sq]
  apply integral_mono_ae r.failure_integrable
    (r.fullL2.norm.integrable_sq.sub r.goodL2.norm.integrable_sq)
  filter_upwards [r.nonneg, r.restrict] with x hx hy
  simp only [Pi.sub_apply, inner_sub_left, real_inner_self_eq_norm_sq]
  exact sub_le_sub_left (by
    rw [← real_inner_self_eq_norm_sq]
    exact inner_mono hx hy) _

theorem failure_probability {Q p : ℝ} (hq : 0 < Q)
    (hfull : r.joint univ univ / Q = 1) (hgood : 1-p ≤ r.marginal univ / Q) :
    r.failureMass ≤ Q * p := by
  rw [div_eq_iff hq.ne'] at hfull
  rw [le_div_iff₀ hq] at hgood
  linarith [r.mass_loss]

theorem marginal_nonneg (A : Set Ω) : 0 ≤ r.marginal A :=
  integral_nonneg (fun _ => sq_nonneg _)

end Rows
end KSVacuum.Transfer
