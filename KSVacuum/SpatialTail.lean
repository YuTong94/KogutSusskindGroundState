import KSVacuum.LogThreshold
import KSVacuum.SpatialTilt
import Mathlib.Analysis.PSeries

/-!
# The one-slice exceptional sum in §6

The nominal spacing can be strictly smaller than x/k on the uneven
grid. The sum is bounded by extending the set of sizes to all positive
integers. This works without a bound on the number of reductions.
-/

noncomputable section
open Real Finset
namespace KSVacuum

theorem Plan.positive_input {N M : ℕ} (r : Plan N M) {k : ℕ} (hk : k ∈ r.inputs) :
    0 < k := by
  induction r with
  | done => simp [inputs] at hk
  | step s t ih =>
    rw [inputs,mem_insert] at hk
    exact hk.elim (fun h => h.symm ▸ s.pos.trans_le s.le) ih

namespace Weak
open Scales
variable {x r c K : ℝ}

theorem tail_mono (hc : 0 < c) (hr : 0 < r) (h : r ≤ x) :
    tail c r ≤ tail c x := by
  unfold tail
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (rpow_le_rpow_of_nonpos hr h (by unfold q; norm_num)) (by linarith))

private theorem split_failure (hc : 0 < c) (hx : 0 < x) (hK : 0 ≤ K)
    {p : ℝ} {k : ℕ} (hk : 0 < k) (h : p ≤ K * (k:ℝ)^2 * tail c (x/k)) :
    p * (k:ℝ)^4 ≤ K * constant (c/2) 8 * x^8 * tail (c/2) x * ((k:ℝ)^2)⁻¹ := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 < x / k := by positivity
  have hd : 0 < c/2 := by positivity
  have e : tail c (x/k) = tail (c/2) (x/k) * tail (c/2) (x/k) := by
    unfold tail
    rw [← exp_add]
    congr 1
    ring
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [e]
  calc
    _ ≤ K * (k:ℝ)^2 * (constant (c/2) 8 * (x/k)^8 * tail (c/2) x) * (k:ℝ)^4 := by
      have h₁ := tail_le hd hr 8
      have h₂ := tail_mono hd hr (div_le_self hx.le hk')
      have h₃ : 0 < tail (c/2) (x/k) := exp_pos _
      have h₄ := constant_pos hd 8
      gcongr
    _ = _ := by field_simp

def tailCoeff (K c : ℝ) := K * constant (c/2) 8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹

theorem tailCoeff_nonneg (hK : 0 ≤ K) (hc : 0 < c) : 0 ≤ tailCoeff K c := by
  unfold tailCoeff
  exact mul_nonneg (mul_nonneg hK (constant_pos (half_pos hc) _).le)
    (tsum_nonneg fun _ => by positivity)

theorem sum_penalty (hc : 0 < c) (hx : 0 < x) (hK : 0 ≤ K)
    {N M : ℕ} (s : Plan N M) {p : ℕ → ℝ}
    (h : ∀ k ∈ s.inputs, p k ≤ K * (k:ℝ)^2 * tail c (x/k)) :
    ∑ k ∈ s.inputs, p k * (k:ℝ)^4 ≤ tailCoeff K c * x^8 * tail (c/2) x := by
  have a := constant_pos (half_pos hc) 8
  have b : 0 < tail (c/2) x := exp_pos _
  refine (sum_le_sum (fun k hk => split_failure hc hx hK
    (s.positive_input hk) (h k hk))).trans ?_
  rw [← mul_sum]
  have ht := (summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum
    s.inputs (fun _ _ => by positivity)
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by unfold tailCoeff; ring)

theorem tilted_penalty (hc : 0 < c) (hK : 0 ≤ K) (D J : ℝ) (hJ : 0 ≤ J)
    {ε : ℝ} (he : 0 < ε) :
    small (fun x => ∀ {N M : ℕ} (s : Plan N M) (p : ℕ → ℝ) (B C : ℝ),
      B ≤ D * R x ^ 7 → 0 ≤ C → C ≤ J →
      (∀ k ∈ s.inputs, p k ≤ K * (k:ℝ)^2 * tail c (x/k)) →
      exp (1+B) * (C / x * ∑ k ∈ s.inputs, p k * (k:ℝ)^4) ≤ ε) := by
  apply ((eventual_tail (half_pos hc) 1 D 7).and
    (eventual_decay (by norm_num : (0:ℝ) < 7) (J*tailCoeff K c) 0 he)).mono
  rintro x hx _ ⟨ha,hb⟩ N M s p B C hB hC hJ' hp
  have hD := tailCoeff_nonneg hK hc
  have hz : 0 < tail (c/2) x := exp_pos _
  have h : exp (1+B) * tail (c/2) x ≤ 1 := by
    rw [tail,← exp_add,exp_le_one_iff]
    linarith
  rw [pow_zero,mul_one,rpow_ofNat] at hb
  calc
    _ ≤ exp (1+B) * (C / x * (tailCoeff K c * x^8 * tail (c/2) x)) := by
      have := sum_penalty hc hx hK s hp
      gcongr
    _ = C * tailCoeff K c * x^7 * (exp (1+B) * tail (c/2) x) := by field_simp
    _ ≤ J * tailCoeff K c * x^7 * 1 := by gcongr
    _ ≤ ε := by rwa [mul_one]

end Weak
end KSVacuum
