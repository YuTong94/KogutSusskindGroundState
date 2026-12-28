import KSVacuum.Smoothing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Module

/-!
# Global stability of the explicit radial normalization

The derivative of the middle polynomial is a binomial tail. Monotonicity
and reflection give a Lipschitz constant one for the denominator and
four for the quaternion map, including the smoothing interval.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum.Smoothing

private def middle (u : ℝ) :=
  21*u^6 - 60*u^7 + 135/2*u^8 - 35*u^9 + 7*u^10

private theorem middle_deriv (x : ℝ) :
    HasDerivAt middle (126*x^5*(1-x)^4 + 84*x^6*(1-x)^3 +
      36*x^7*(1-x)^2 + 9*x^8*(1-x) + x^9) x := by
  have h := (((((hasDerivAt_pow 6 x).const_mul 21).fun_sub
    ((hasDerivAt_pow 7 x).const_mul 60)).fun_add
    ((hasDerivAt_pow 8 x).const_mul (135/2))).fun_sub
    ((hasDerivAt_pow 9 x).const_mul 35)).fun_add ((hasDerivAt_pow 10 x).const_mul 7)
  convert h using 1
  · rfl
  norm_num
  ring

private theorem middle_mono : MonotoneOn middle (Set.Icc 0 1) := by
  have h : Differentiable ℝ middle := fun x => (middle_deriv x).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.continuous.continuousOn h.differentiableOn
  intro z hz
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := interior_subset hz
  have hz0 := hz'.1
  have hz1 := sub_nonneg.mpr hz'.2
  rw [(middle_deriv z).deriv]
  positivity

theorem ramp_reflect (x : ℝ) : ramp x = x - 1/2 + ramp (1-x) := by
  unfold ramp
  have a : 1 - x - 1 = -x := by ring
  have b : 1 - (1-x) = x := by ring
  rw [a,b]
  rcases le_or_gt x 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith : x-1 ≤ 0),
      max_eq_left (by linarith : 0 ≤ 1-x), max_eq_left (by linarith : 0 ≤ -x)]
    linarith [factor_symm x]
  · rw [max_eq_left h.le, max_eq_right (by linarith : -x ≤ 0)]
    rcases le_or_gt x 1 with k | k
    · rw [max_eq_right (by linarith : x-1 ≤ 0), max_eq_left (by linarith : 0 ≤ 1-x)]
      linarith [factor_symm x]
    · rw [max_eq_left (by linarith : 0 ≤ x-1), max_eq_right (by linarith : 1-x ≤ 0)]
      linarith [factor_symm x]

theorem ramp_mono : Monotone ramp := by
  have hm : MonotoneOn ramp (Set.Icc 0 1) := by
    have k (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) : ramp x = middle x := by
      rw [ramp_middle h.1 h.2]
      unfold factor middle
      ring
    intro x hx y hy e
    rw [k x hx, k y hy]
    exact middle_mono hx hy e
  intro x y h
  rcases le_or_gt x 0 with hx | hx
  · rw [ramp_left hx]
    exact (ramp_bounds y).1
  rcases le_or_gt 1 x with h1 | h1
  · rw [ramp_right h1, ramp_right (h1.trans h)]
    linarith
  rcases le_or_gt y 1 with hy | hy
  · exact hm ⟨hx.le,h1.le⟩ ⟨hx.le.trans h,hy⟩ h
  · have e := hm ⟨hx.le,h1.le⟩ ⟨zero_le_one,le_rfl⟩ h1.le
    rw [ramp_right le_rfl] at e
    rw [ramp_right hy.le]
    linarith

theorem denom_lip (x y : ℝ) : |denom x - denom y| ≤ |x-y| := by
  have h (u v : ℝ) (e : u ≤ v) : 0 ≤ denom v - denom u ∧ denom v - denom u ≤ v-u := by
    let a := 10*u-9/2
    let b := 10*v-9/2
    have h₁ := ramp_mono (show a ≤ b by unfold a b; linarith)
    have h₂ := ramp_mono (show 1-b ≤ 1-a by unfold a b; linarith)
    have h₃ := ramp_reflect a
    have h₄ := ramp_reflect b
    unfold denom
    unfold a b at *
    constructor <;> linarith
  rcases le_total x y with g | g
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (h x y g).1,
      abs_of_nonneg (sub_nonneg.mpr g)]
    exact (h x y g).2
  · rw [abs_of_nonneg (h y x g).1, abs_of_nonneg (sub_nonneg.mpr g)]
    exact (h y x g).2

theorem normalize_lip (q r u v : ℍ) :
    ‖profile.normalize q u - profile.normalize r v‖ ≤ 4 * ‖q-r‖ := by
  let a := denom ‖q‖
  let b := denom ‖r‖
  let Q := profile.normalize q u
  let R := profile.normalize r v
  have ha : 1/2 ≤ a := (le_max_left _ _).trans (denom_ge _)
  have hb : 0 < b := denom_pos _
  have e : a • Q = q := by
    rw [show Q = a⁻¹ • q from normalize_eq _ _, smul_inv_smul₀ (by linarith : a ≠ 0)]
  have f : b • R = r := by
    rw [show R = b⁻¹ • r from normalize_eq _ _, smul_inv_smul₀ hb.ne']
  have hr : ‖R‖ ≤ 1 := by
    rw [show R = b⁻¹ • r from normalize_eq _ _, norm_smul_of_nonneg (by positivity),
      inv_mul_le_iff₀ hb, mul_one]
    exact (le_max_right _ _).trans (denom_ge _)
  have k : a • (Q-R) = q-r + (b-a) • R := by
    rw [smul_sub, e, sub_smul, f]
    abel
  have d : |b-a| ≤ ‖q-r‖ := by
    rw [abs_sub_comm]
    exact (denom_lip _ _).trans (abs_norm_sub_norm_le _ _)
  have w := norm_add_le (q-r) ((b-a) • R)
  rw [← k, norm_smul_of_nonneg (by linarith : 0 ≤ a), norm_smul, Real.norm_eq_abs] at w
  change ‖Q-R‖ ≤ _
  linarith [mul_le_of_le_one_right (abs_nonneg (b-a)) hr,
    mul_le_mul_of_nonneg_right ha (norm_nonneg (Q-R))]

end KSVacuum.Smoothing
