import KSVacuum.RampBounds

/-!
# Scalar cutoff threshold for the proposed powers

The estimate is uniform in every N ≤ S. The omitted electric energy
has order S^344 while the square completion costs at most a fixed
multiple of S^274. The coefficient of S^(−10) may be any fixed
positive number.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical.Ramp

set_option maxRecDepth 4000
variable {X c z : ℝ} {N S : ℕ}

theorem budget_power (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) :
    budget N (initial X S) ≤ 24 * D X * (S:ℝ)^132 := by
  have ha := (initial_range hX hS).1
  rw [budget,div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_right (raw_power hS hN) (inv_nonneg.mpr ha.le)).trans_eq
  rw [initial_inv]
  ring

theorem electric_power (X : ℝ) (hS : 2 ≤ S) :
    initial X S * (((twiceSpin S:ℕ):ℝ)/2)^2/2 =
      X/(1+X)/2 * (S:ℝ)^344 := by
  have s : 0 < (S:ℝ) := by exact_mod_cast (by omega : 0 < S)
  have e : ((twiceSpin S:ℕ):ℝ) / 2 = (S:ℝ)^236 := by
    unfold twiceSpin
    push_cast
    ring
  rw [e,initial,← pow_mul,show 236*2 = 128+344 by decide,pow_add,← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  ring

theorem block_balance {B M k : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hX : 0 < X) (hM : 0 ≤ M) (hz : 1 ≤ z) (hB : 0 ≤ B) (hb : B ≤ M*z^132)
    (h : (M + 3*X/2 + M^2/c)/k ≤ z) :
    B + 3*X/2 ≤ k*z^344 - B^2/(c/z^10) := by
  have p := zero_lt_one.trans_le hz
  have e : B^2/(c/z^10) ≤ M^2/c*z^274 := by
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ hB hb 2) (by positivity : 0 ≤ c/z^10)).trans_eq
    rw [div_div_eq_mul_div]
    ring
  rw [le_sub_iff_add_le]
  calc
    _ ≤ M*z^274 + (3*X/2)*z^274 + M^2/c*z^274 := by
      refine add_le_add (add_le_add (hb.trans ?_) ?_) e
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) hM
      · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)
    _ = (M+3*X/2+M^2/c)*z^274 := by ring
    _ ≤ k*z*z^274 := mul_le_mul_of_nonneg_right ((div_le_iff₀' hk).mp h) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) hk.le

theorem threshold_eventually (hX : 0 < X) (hc : 0 < c) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S,
      budget N (initial X S) + 3*X/2 ≤
        threshold N (initial X S) (((twiceSpin S:ℕ):ℝ)/2) (c/(S:ℝ)^10) := by
  let M := 24 * D X
  let k := X/(1+X)/2
  have p : 0 < k := by unfold k; positivity
  have e : 0 ≤ M := by unfold M D; positivity
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((M+3*X/2+M^2/c)/k))] with S hS hs
  intro N hN
  rw [threshold,electric_power X hS]
  have a := (initial_range hX hS).1
  exact block_balance hc p hX e (by exact_mod_cast (by omega : 1 ≤ S))
    (by unfold budget; positivity) (budget_power hX hS hN) hs

theorem compress_eventually (hX : 0 < X) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S,
      budget N (initial X S) + 3*X/2 ≤ threshold N (initial X S)
        (((twiceSpin S:ℕ):ℝ)/2) (compressionError g (1/(S:ℝ)^5)) := by
  filter_upwards [threshold_eventually hX (show 0 < g/10 by positivity)] with S hS
  intro N hN
  rw [show compressionError g (1/(S:ℝ)^5) = g/10/(S:ℝ)^10 by
    unfold compressionError; rw [div_pow,one_pow,← pow_mul]; ring]
  exact hS N hN

end KSVacuum.Physical.Ramp
