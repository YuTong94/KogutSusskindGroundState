import KSVacuum.ScaleLoss
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Total width of parent collars

The whole loss is bounded by 2b(1+A log(1/b)) + 8Ab. Ratios greater
than two are allowed at any step.
-/

noncomputable section
open Finset Real Filter
open scoped Topology
namespace KSVacuum.Scales

theorem sqrt_spacing {r : ℕ → ℝ} (n : ℕ) (hpos : ∀ i, 0 ≤ r i)
    (h : ∀ i < n, 2*r (i+1) ≤ r i) :
    ∑ i ∈ range n, sqrt (r i) ≤ 4*sqrt (r 0) := by
  have e : ∑ i ∈ range n, sqrt (r i) ≤ 4*sqrt (r 0) - 4*sqrt (r n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : 4*sqrt (r (n+1)) ≤ 3*sqrt (r n) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,mul_pow,sq_sqrt (hpos _),sq_sqrt (hpos _)]
        linarith [h n (by omega),hpos (n+1)]
      rw [sum_range_succ]
      linarith [ih (fun i hi => h i (by omega))]
  linarith [sqrt_nonneg (r n)]

theorem collar_one {A b r : ℝ} (ha : 0 ≤ A) (hb : 0 < b) (hr : 0 < r) :
    r*(1+A*log (1/r)) ≤ (1+A*log (1/b))*r + (2*A*sqrt b)*sqrt r := by
  have e : r*log (b/r) ≤ 2*sqrt b*sqrt r := by
    have h := log_le_sub_one_of_pos (sqrt_pos.2 (div_pos hb hr))
    rw [log_sqrt (by positivity),sqrt_div hb.le] at h
    have he := mul_le_mul_of_nonneg_left h hr.le
    have hk : r * (sqrt b / sqrt r) = sqrt b * sqrt r := by
      field_simp
      rw [sq_sqrt hr.le]
    linarith
  rw [log_div hb.ne' hr.ne'] at e
  rw [one_div,one_div,log_inv,log_inv]
  linarith only [mul_le_mul_of_nonneg_left e ha]

def widthCap (A b : ℝ) := (1+A*log (1/b))*(2*b) + 8*A*b

theorem collars {r : ℕ → ℝ} {A b : ℝ} (n : ℕ)
    (ha : 0 ≤ A) (hp : ∀ i, 0 < r i) (hb : r 0 ≤ b) (hu : b ≤ 1)
    (h : ∀ i < n, 2*r (i+1) ≤ r i) :
    ∑ i ∈ range n, r i * (1+A*log (1/r i)) ≤ widthCap A b := by
  have hb' := (hp 0).trans_le hb
  apply (sum_le_sum (s := range n) (fun i _ => collar_one ha hb' (hp i))).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,widthCap]
  apply add_le_add
  · have hlog : 0 ≤ log (1/b) := log_nonneg ((one_le_div hb').mpr hu)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [sum_spacing n (fun i => (hp i).le) h]
  · have e := (sqrt_spacing n (fun i => (hp i).le) h).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hb) (by norm_num))
    apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*A*sqrt b)).trans
    nlinarith [congrArg (fun x => A*x) (sq_sqrt hb'.le)]

theorem width_tendsto (A : ℝ) : Tendsto (widthCap A) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun b : ℝ => log b * b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hb : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (hb.const_mul (2+8*A)).sub (h.const_mul (2*A))
  simp only [mul_zero, sub_zero] at he
  apply he.congr'
  refine Eventually.of_forall fun b => ?_
  simp only [widthCap,one_div,log_inv]
  ring

end KSVacuum.Scales
