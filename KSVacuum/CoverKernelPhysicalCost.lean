import KSVacuum.CoverKernelFree
import KSVacuum.RectJetRooted

/-!
# Pricing the support polynomial, diameter and marked fine-root displacement
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar.Forest.Rect
variable {k r s d : ℕ} {α C D R : ℝ}

/-- Rate in parent-cell units. -/
def rate (k : ℕ) (α : ℝ) := α*k/12

def factor (k : ℕ) (α : ℝ) := (24*varCost k)^2 * Jets.moment 6 (α/4)

def majorant (k : ℕ) (α B : ℝ) := factor k α * exp (18*rate k α) * B

theorem rate_pos (a : 0 < α) (p : 0 < k) : 0 < rate k α := by
  unfold rate
  positivity

theorem factor_nonneg (a : 0 < α) : 0 ≤ factor k α := by
  unfold factor Jets.moment
  positivity

theorem majorant_nonneg (a : 0 < α) (b : 0 ≤ C) : 0 ≤ majorant k α C :=
  mul_nonneg (mul_nonneg (factor_nonneg a) (exp_pos _).le) b

theorem scaled_distance (a : 0 < α) (u : s ≤ r/k+6) (v : d ≤ 2*(r/k+6)) :
    rate k α * d + α/2 * r ≤ -rate k α * s + 18*rate k α + 3*α/4 * r := by
  have b : 0 ≤ rate k α := by unfold rate; positivity
  have t : ((d:ℝ) + s) ≤ 3 * (((r/k:ℕ):ℝ)+6) := by
    exact_mod_cast (show d + s ≤ 3 * (r/k+6) by omega)
  have q : ((r/k:ℕ):ℝ)*k ≤ r := by exact_mod_cast Nat.div_mul_le_self r k
  have e : rate k α * ((d:ℝ) + s) ≤ α/4*r + 18*rate k α := by
    refine (mul_le_mul_of_nonneg_left t b).trans ?_
    calc
      _ = α/4 * (((r/k:ℕ):ℝ)*k) + 18*rate k α := by unfold rate; ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left q (by positivity)) _
  linarith

theorem charged_entry (a : 0 < α) (u : s ≤ r/k+6) (v : d ≤ 2*(r/k+6))
    (e : 0 ≤ C) {g : ℝ} (h : |g| ≤ C * (exp (α/2*r) * |D|)) :
    exp (rate k α * d) * |g| ≤ exp (-rate k α * s) *
      (exp (18*rate k α) * C) * (exp (3*α/4 * r) * |D|) := by
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  have b := exp_le_exp.mpr (scaled_distance a u v)
  rw [exp_add,exp_add,exp_add] at b
  convert mul_le_mul_of_nonneg_right b (mul_nonneg e (abs_nonneg D)) using 1 <;> ring

theorem charged_total (b : 0 ≤ C)
    (h : R ≤ factor k α * exp (α/4 * r)) :
    R * (exp (-rate k α * s) * (exp (18*rate k α) * C) * (exp (3*α/4 * r) * |D|)) ≤
      exp (-rate k α * s) * majorant k α C * (exp (α*r) * |D|) := by
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [show α * (r:ℝ) = α/4*r + 3*α/4*r by ring,exp_add]
  unfold majorant
  ring

end Physical

end KSVacuum.Hessian.Cover
