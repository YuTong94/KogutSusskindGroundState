import KSVacuum.MicroBarrierSmall

/-!
# From one-sided comparisons to the logarithmic error per link
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

private theorem log_keep {x t : ℝ} (p : 0 ≤ x) (u : x ≤ 1/2) (v : x ≤ t) :
    -2*t ≤ log (1-x) := by
  have d : 0 < 1-x := by linarith only [u]
  have w := log_le_sub_one_of_pos (inv_pos.mpr d)
  rw [log_inv] at w
  have m : (1-x)⁻¹ ≤ 1+2*x := by
    rw [← one_div,div_le_iff₀ d]
    nlinarith only [mul_le_mul_of_nonneg_left u p]
  linarith only [v,m,w]

theorem ratio_bound {u v t α β p x : ℝ} {n : ℕ} (b : 0 ≤ β)
    (u₀ : 0 ≤ u) (u₁ : u ≤ 1/2) (u₂ : u ≤ t)
    (v₀ : 0 ≤ v) (v₁ : v ≤ 1/2) (v₂ : v ≤ t)
    (lo : exp (p-α-β) * (1-u)^n ≤ x)
    (hi : (1-v)^n * x ≤ exp (p+α)) :
    |log (x / exp p)| ≤ α + β + 2*(n:ℝ)*t := by
  have a : 0 < 1-u := by linarith only [u₁]
  have c : 0 < 1-v := by linarith only [v₁]
  have d := log_le_log (mul_pos (exp_pos _) (pow_pos a n)) lo
  have y : 0 < x := (mul_pos (exp_pos _) (pow_pos a n)).trans_le lo
  have e := log_le_log (mul_pos (pow_pos c n) y) hi
  rw [log_mul (exp_pos _).ne' (pow_pos a n).ne',log_exp,log_pow] at d
  rw [log_mul (pow_pos c n).ne' y.ne',log_exp,log_pow] at e
  rw [log_div y.ne' (exp_pos _).ne',log_exp,abs_le]
  have k : 0 ≤ (n:ℝ) := by positivity
  constructor
  · linarith only [d,mul_le_mul_of_nonneg_left (log_keep u₀ u₁ u₂) k]
  linarith only [b,e,mul_le_mul_of_nonneg_left (log_keep v₀ v₁ v₂) k]

def errorPrice (C : ℝ) := residualPrice C + 3

theorem errorPrice_pos {C : ℝ} (h : 0 ≤ C) : 0 < errorPrice C :=
  add_pos_of_nonneg_of_pos (residualPrice_nonneg h) (by norm_num)

variable {a c R S C H : ℝ} (t : TimeWindow c R S H) (z : AccurateStep a c R C H)
include t z

theorem scaled_ratio (I : Type) [Fintype I] (hC : 0 ≤ C) (hH : 0 ≤ H)
    {x p : ℝ}
    (lo : exp (p-residualTotal I a C*c^4-(Fintype.card I:ℝ)*loss a c R H*c) *
      (1-leakage a c (radial R))^Fintype.card I ≤ x)
    (hi : (1-exitCost a c R)^Fintype.card I * x ≤ exp (p+residualTotal I a C*c^4)) :
    |log (x / exp p)| ≤ errorPrice C * (Fintype.card I:ℝ) * a^4 := by
  have m : 0 ≤ (Fintype.card I:ℝ) := by positivity
  have h := loss_nonneg (c := c) (R := R) z.pos hH
  have w := mul_nonneg m h
  refine (ratio_bound (mul_nonneg w t.time.le) (leakage_pos ..).le z.boundary z.leak
    (exitCost_pos ..).le z.cost z.bridge lo hi).trans ?_
  have u := mul_le_of_le_one_right (residualTotal_nonneg I a hC)
    (pow_le_one₀ t.time.le t.cap (n := 4))
  have q := (mul_le_of_le_one_right w t.cap).trans
    (mul_le_mul_of_nonneg_left z.correction m)
  unfold errorPrice residualTotal at *
  linarith only [u,q]

end Barrier

end KSVacuum.Physical.PW.Micro
