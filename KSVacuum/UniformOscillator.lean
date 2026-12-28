import KSVacuum.HeatModes
import KSVacuum.Occupations

/-!
# Uniform shifted trace and its large-time limit

The dominating function uses only the frequency floor c and the
lower time cutoff a. It applies simultaneously to all side lengths
and strengths in a compact positive interval.
-/

noncomputable section
open Filter Real Finset
open scoped Topology
namespace KSVacuum.Oscillator
variable {c a t w : ℝ}

def rate (a c t : ℝ) := exp (-((t-a)*c)) / (1-exp (-a*c))
def envelope (a c t : ℝ) := exp (rate a c t * heatCap a)

theorem denom_pos (ha : 0 < a) (hc : 0 < c) : 0 < 1-exp (-a*c) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hc))

theorem rate_pos (ha : 0 < a) (hc : 0 < c) (t : ℝ) : 0 < rate a c t :=
  div_pos (exp_pos _) (denom_pos ha hc)

theorem geometric_bound (ha : 0 < a) (hc : 0 < c) (ht : a ≤ t) (hw : c ≤ w) :
    (1-exp (-t*w))⁻¹ ≤ exp (rate a c t * exp (-a*w)) := by
  have hw' := hc.trans_le hw
  have ht' := ha.trans_le ht
  have h := denom_pos ht' hw'
  have he : 1-exp (-a*c) ≤ 1-exp (-t*w) :=
    sub_le_sub_left (exp_le_exp.mpr (by
      rw [neg_mul,neg_mul]
      exact neg_le_neg (mul_le_mul ht hw hc.le ht'.le))) _
  have e : exp (-t*w) ≤ exp (-((t-a)*c)) * exp (-a*w) := by
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht)]
  have k := div_le_div₀ (by positivity) e (denom_pos ha hc) he
  rw [← div_mul_eq_mul_div] at k
  have hi : (1-exp (-t*w))⁻¹ = exp (-t*w)/(1-exp (-t*w)) + 1 := by
    rw [← one_div,div_eq_iff h.ne',add_mul,div_mul_cancel₀ _ h.ne']
    ring
  rw [hi]
  exact (add_le_add k le_rfl).trans (add_one_le_exp _)

theorem envelope_mono (ha : 0 < a) (hc : 0 < c) : Antitone (envelope a c) := by
  intro t u h
  unfold envelope rate
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (heatCap_pos ha).le
  apply div_le_div_of_nonneg_right _ (denom_pos ha hc).le
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hc.le))

theorem envelope_limit (a : ℝ) (hc : 0 < c) :
    Tendsto (envelope a c) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => (t-a)*c) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-a) tendsto_id).atTop_mul_const hc
  have e := (((tendsto_exp_neg_atTop_nhds_zero.comp h).div_const
    (1-exp (-a*c))).mul_const (heatCap a)).rexp
  rw [zero_div,zero_mul,exp_zero] at e
  exact e

variable {ι : Type*} [Fintype ι] {N M : ℕ} {ω : ι → ℝ}

theorem Modes.partition_bound (m : Modes N ω) (hn : 0 < N)
    (ha : 0 < a) (hc : 0 < c) (ht : a ≤ t) (hw : ∀ i, c ≤ ω i) :
    partition ω t ≤ envelope a c t := by
  unfold partition envelope
  apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (m.heat hn ha)
    (rate_pos ha hc t).le))
  rw [mul_sum,exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (denom_pos (ha.trans_le ht)
    (hc.trans_le (hw i))).le) (fun i _ => geometric_bound ha hc ht (hw _))

theorem Modes.shifted_trace (m : Modes N ω) (hn : 0 < N) {S : HeatSpectrum}
    (hs : Dominated S ω) (ha : 0 < a) (hc : 0 < c) (ht : a ≤ t) (hw : ∀ i, c ≤ ω i) :
    S.Q t ≤ envelope a c t :=
  (hs.bound (fun i => hc.trans_le (hw i)) (ha.trans_le ht)).trans
    (m.partition_bound hn ha hc ht hw)

theorem Modes.pinned_trace (m : Modes N ω) (hn : 0 < N) {S : HeatSpectrum}
    (hs : Dominated S ω) (r : Plan N M) {α : ℝ} (ha : 1/4 ≤ α) (hu : α ≤ 1)
    (he : ∀ i, Hodge.stiffness r α (m.A i) = (ω i)^2)
    (ht : 1 ≤ t) : S.Q t ≤ envelope 1 (2/5) t :=
  m.shifted_trace hn hs zero_lt_one (by norm_num) ht (m.pinned_floor hn r ha hu he)

/-- Time depends only on the desired accuracy, including the threshold
1.1 used in the two-time gap test. -/
theorem uniform_time {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t ≥ T, envelope 1 (2/5) t ≤ 1 + ε := by
  have h := (envelope_limit 1 (by norm_num : (0:ℝ) < 2/5)).eventually
    (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith))
  obtain ⟨T,hT,hT'⟩ := (h.and (eventually_ge_atTop 1)).exists
  exact ⟨T,hT',fun _ ht => (envelope_mono zero_lt_one (by norm_num) ht).trans hT.le⟩

end KSVacuum.Oscillator
