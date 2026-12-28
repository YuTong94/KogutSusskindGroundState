import KSVacuum.MixedTrace

/-!
# Squeezing sampled traces by arbitrarily short exact intervals
-/

noncomputable section
open Filter Topology Real
namespace KSVacuum.Physical

variable {t c z : ℝ} {d f : ℕ → ℝ} {l : ℕ → ℕ}

theorem short_interval_squeeze (ht : 0 < t)
    (h : ∀ τ, 0 < τ → τ < t → ∃ a b : ℕ → ℝ,
      Tendsto a atTop (𝓝 (exp (-τ*c)*z)) ∧ Tendsto b atTop (𝓝 (exp (τ*c)*z)) ∧
      ∀ᶠ n in atTop, a n ≤ f n ∧ f n ≤ b n) :
    Tendsto f atTop (𝓝 z) := by
  have id0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have low : Tendsto (fun τ => exp (-τ*c)*z) (𝓝[>] 0) (𝓝 z) := by
    simpa using! (id0.neg.mul_const c).rexp.mul_const z
  have high : Tendsto (fun τ => exp (τ*c)*z) (𝓝[>] 0) (𝓝 z) := by
    simpa using! (id0.mul_const c).rexp.mul_const z
  have r : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ ∧ τ < t :=
    (show ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ from self_mem_nhdsWithin).and
      (id0.eventually (gt_mem_nhds ht))
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨τ,⟨hp,hq⟩,k⟩ := (r.and (low.eventually (lt_mem_nhds hx))).exists
    obtain ⟨a,b,ha,_,u⟩ := h τ hp hq
    filter_upwards [u,ha.eventually (lt_mem_nhds k)] with n v w
    exact lt_of_lt_of_le w v.1
  · intro x hx
    obtain ⟨τ,⟨hp,hq⟩,k⟩ := (r.and (high.eventually (gt_mem_nhds hx))).exists
    obtain ⟨a,b,_,hb,u⟩ := h τ hp hq
    filter_upwards [u,hb.eventually (gt_mem_nhds k)] with n v w
    exact lt_of_le_of_lt v.2 w

theorem split_segment (h : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))
    (hl : ∀ n, t = l n * d n) {τ : ℝ} (hp : 0 < τ) (hq : τ < t) :
    ∃ k : ℕ → ℕ, (∀ n, τ ≤ k n * d n) ∧
      Tendsto (fun n => k n * d n) atTop (𝓝 τ) ∧
      Tendsto (fun n => ((l n - k n : ℕ):ℝ)*d n) atTop (𝓝 (t-τ)) ∧
      ∀ᶠ n in atTop, k n < l n := by
  let k (n : ℕ) := ⌈τ / d n⌉₊
  have a (n : ℕ) : τ ≤ k n * d n := (div_le_iff₀ (h n)).mp (Nat.le_ceil _)
  have b (n : ℕ) : k n * d n ≤ τ + d n := by
    have e := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg hp.le (h n).le)).le (h n).le
    rwa [add_mul,one_mul,div_mul_cancel₀ _ (h n).ne'] at e
  have c : Tendsto (fun n => k n * d n) atTop (𝓝 τ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hd0.const_add τ) a b
  have e : ∀ᶠ n in atTop, k n < l n := by
    filter_upwards [c.eventually (gt_mem_nhds hq)] with n u
    change k n * d n < t at u
    rw [hl n] at u
    exact_mod_cast lt_of_mul_lt_mul_right u (h n).le
  refine ⟨k,a,c,?_,e⟩
  apply (c.const_sub t).congr'
  filter_upwards [e] with n u
  rw [Nat.cast_sub u.le,sub_mul,← hl]

end KSVacuum.Physical
