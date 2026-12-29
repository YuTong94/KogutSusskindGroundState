import KSVacuum.MicroBarrierRadius

/-!
# Choice of the radial test and control of its exponential loss
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

def steepness (a c : ℝ) := 1/(4*c*a)

def window (a c d g : ℝ) := 1-exp (steepness a c * (g-d))

def leakage (a c d : ℝ) := exp (-(d/(8*c))/a)

def penalty (a c d K : ℝ) := (1+K)/(2*a) * leakage a c d

variable {a c d g K : ℝ}

theorem steepness_pos (ha : 0 < a) (hc : 0 < c) : 0 < steepness a c := by
  unfold steepness
  positivity

theorem leakage_pos (a c d : ℝ) : 0 < leakage a c d := exp_pos _

theorem penalty_nonneg (ha : 0 < a) (hK : 0 ≤ K) : 0 ≤ penalty a c d K :=
  mul_nonneg (by positivity) (leakage_pos ..).le

theorem window_le_one (a c d g : ℝ) : window a c d g ≤ 1 :=
  sub_le_self _ (exp_pos _).le

variable (ha : 0 < a) (hc : 0 < c)
include ha hc

theorem window_pos (h : g < d) : 0 < window a c d g := by
  rw [window,sub_pos,exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (steepness_pos ha hc) (sub_neg.mpr h)

theorem window_outside (h : d ≤ g) : window a c d g ≤ 0 := by
  rw [window,sub_nonpos]
  exact one_le_exp (mul_nonneg (steepness_pos ha hc).le (sub_nonneg.mpr h))

theorem leakage_bound (u : g ≤ d/2) :
    exp (steepness a c * (g-d)) ≤ leakage a c d := by
  apply exp_le_exp.mpr
  unfold steepness
  field_simp
  linarith only [u]

theorem window_inside (u : g ≤ d/2) : 1-leakage a c d ≤ window a c d g :=
  sub_le_sub_left (leakage_bound ha hc u) _

theorem penalty_identity :
    2 * leakage a c d * steepness a c * ((1+K)*c) = penalty a c d K := by
  unfold penalty steepness
  field_simp
  ring

/-- The transport drift makes the bracket nonpositive on the outer half in
chord coordinates. On its inner half the exponential remainder is uniform. -/
theorem window_error (hK : 0 ≤ K) (h : 0 ≤ g) (hd : g < d)
    (scale : (1+K)*c^2 ≤ d/4) (small : leakage a c d ≤ 1/2)
    {b : ℝ} (bound : b ≤ (1+K)*c - g/(2*c)) :
    -penalty a c d K * window a c d g ≤ -exp (steepness a c * (g-d)) * steepness a c * b := by
  rw [neg_mul,neg_mul,neg_mul,neg_le_neg_iff]
  have t := steepness_pos ha hc
  by_cases l : g ≤ d/2
  · have z := leakage_bound ha hc l
    have v : 1/2 ≤ window a c d g := by linarith only [window_inside ha hc l,small]
    have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z t.le)
      (by positivity : 0 ≤ (1+K)*c)
    have w := mul_le_mul_of_nonneg_left v (penalty_nonneg (c := c) (d := d) ha hK)
    have u := mul_le_mul_of_nonneg_left
      (bound.trans (sub_le_self _ (by positivity))) (mul_nonneg (exp_pos (steepness a c * (g-d))).le t.le)
    linarith only [m,w,u,penalty_identity (d := d) (K := K) ha hc]
  have v : b ≤ 0 := by
    apply bound.trans
    rw [sub_nonpos,le_div_iff₀ (by positivity)]
    linarith only [scale,le_of_not_ge l]
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (exp_pos (steepness a c * (g-d))).le t.le) v).trans
    (mul_nonneg (penalty_nonneg ha hK) (window_pos ha hc hd).le)

end Barrier

end KSVacuum.Physical.PW.Micro
