import KSVacuum.ReferenceSpectrum
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.Jensen

/-!
# Scalar estimates for the free Mehler step

The normalized hyperbolic sine has value one on the free modes.
The convexity estimate on squared frequencies follows from the
nonnegative even-power series.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

def ratio (x : ℝ) := if x = 0 then 1 else sinh x / x

theorem ratio_mul (x : ℝ) : ratio x * x = sinh x := by
  by_cases h : x = 0
  · simp [h]
  · simp [ratio,h]

theorem ratio_ge (hx : 0 ≤ x) : 1 ≤ ratio x := by
  rcases hx.eq_or_lt with e|h
  · simp [ratio,← e]
  · rw [ratio,ite_eq_right h.ne',le_div_iff₀ h,one_mul]
    exact self_le_sinh_iff.mpr hx

theorem ratio_le (hx : 0 ≤ x) : ratio x ≤ cosh x := by
  rcases hx.eq_or_lt with e|h
  · simp [ratio,← e]
  apply le_of_mul_le_mul_right _ h
  rw [ratio_mul]
  refine hasSum_le ?_ (hasSum_sinh x) ((hasSum_cosh x).mul_right x)
  intro n
  rw [pow_succ,div_mul_eq_mul_div,Nat.factorial_succ]
  gcongr
  exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem ratio_error (hx : 0 ≤ x) : (√(ratio x) - 1)^2 ≤ cosh x - 1 := by
  have h := ratio_ge hx
  nlinarith [ratio_le hx,one_le_sqrt.mpr h,sq_sqrt (zero_le_one.trans h)]

theorem cosh_lower (hx : 0 ≤ x) : 1 + x^2/2 ≤ cosh x := by
  have h := pow_le_pow_left₀ (by positivity) (self_le_sinh_iff.mpr (show 0 ≤ x/2 by positivity)) 2
  have k := cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at k
  linarith [cosh_sq (x/2)]

theorem cosh_small (hd : 0 < δ) (hd' : δ ≤ 1) :
    cosh (δ*(2/5)) ≤ 1 + 5/48 * δ^2 := by
  have h : (δ*(2/5))^2/2 < 1 := by nlinarith
  apply (cosh_le_exp_half_sq _).trans
  apply (exp_bound_div_one_sub_of_interval (by positivity) h).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (show δ^2 ≤ 1 from by nlinarith) (sq_nonneg δ)]

theorem cosh_jensen {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (h : ∑ i, b i = 1) {z : ℝ}
    (hz : z^2 = ∑ i, a i ^ 2 * b i) :
    cosh z ≤ ∑ i, cosh (a i) * b i := by
  refine hasSum_le ?_ (hasSum_cosh z) (hasSum_sum fun i _ =>
    (hasSum_cosh (a i)).mul_right (b i))
  intro n
  simp only [pow_mul,div_mul_eq_mul_div,← sum_div,hz]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have k := (convexOn_pow (𝕜 := ℝ) n).map_sum_le (fun i _ => hb i) h
    (p := fun i => a i^2) (fun i _ => Set.mem_Ici.mpr (sq_nonneg (a i)))
  simpa only [smul_eq_mul,mul_comm (b _)] using k

theorem trial_bound (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : α ≤ 1) :
    cosh (δ*x) + α*δ^2/2 * (ratio (δ*x) * y) ≤
      cosh (δ*(x + y/2 + if x < 1 then 1 else 0)) := by
  have p : 0 ≤ δ*x := by positivity
  have h := ratio_ge p
  have h₁ := (cosh_pos (δ*x)).le
  have h₂ := sinh_nonneg_iff.mpr p
  have k : α*δ^2/2*(ratio (δ*x)*y) ≤ δ^2/2*(ratio (δ*x)*y) := by
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg _) hu
  split
  · rw [show δ*(x+y/2+1) = δ*x+δ*(y/2+1) by ring, cosh_add]
    have e : 1 + δ^2/2*y ≤ cosh (δ*(y/2+1)) :=
      le_trans (by nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg y)])
        (cosh_lower (by positivity))
    have l := mul_le_mul_of_nonneg_left (ratio_le p) (show 0 ≤ δ^2/2*y by positivity)
    linarith only [k,mul_le_mul_of_nonneg_left e h₁,l,
      mul_nonneg h₂ (sinh_nonneg_iff.mpr (show 0 ≤ δ*(y/2+1) by positivity))]
  next ht =>
    rw [add_zero,mul_add,cosh_add]
    have e := mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr
      (show 0 ≤ δ*(y/2) by positivity)) h₂
    have f := mul_le_mul_of_nonneg_left (not_lt.mp ht)
      (mul_nonneg (sq_nonneg δ) (mul_nonneg (zero_le_one.trans h) hy))
    rw [← ratio_mul (δ*x)] at e ⊢
    linarith only [k,e,f,mul_le_mul_of_nonneg_left (one_le_cosh (δ*(y/2))) h₁]

end KSVacuum.Oscillator.Mesh
