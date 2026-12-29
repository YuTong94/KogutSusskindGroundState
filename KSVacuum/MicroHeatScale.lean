import KSVacuum.MicroHeatImages

/-!
# The physical Haar normalization for a radius-two three-sphere
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def heatScale (t : ℝ) := √(8*π) / (t*√t)

variable {t : ℝ} (ht : 0 < t)
include ht

theorem heatScale_pos : 0 < heatScale t := by unfold heatScale; positivity

theorem cubic_root : t ^ ((3:ℝ)/2) = t*√t := by
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num,rpow_add ht,rpow_one,sqrt_eq_rpow]

theorem amplitude_scale : amplitude t = 2 * exp (t/8) * heatScale t := by
  rw [amplitude,reducedTime,sqrt_div ht.le,heatScale]
  field_simp

theorem heatScale_rpow : heatScale t = √(8*π) * t ^ (-((3:ℝ)/2)) := by
  rw [heatScale,rpow_neg ht.le,cubic_root ht,div_eq_mul_inv]

omit ht in
theorem root_ratio : √(8*π) * √(2*π) = 4*π := by
  rw [← sqrt_mul (by positivity),show 8*π*(2*π) = (4*π)^2 by ring,sqrt_sq (by positivity)]

/-- The factor multiplying the sum divided by sine in the image formula. -/
theorem amplitude_formula : amplitude t = 16*π^2*exp (t/8) / ((2*π*t) ^ ((3:ℝ)/2)) := by
  rw [amplitude_scale ht,cubic_root (by positivity : 0 < 2*π*t),heatScale,
    sqrt_mul (by positivity : 0 ≤ 2*π),
    (eq_div_iff (by positivity : √(2*π) ≠ 0)).mpr root_ratio]
  field_simp
  ring

theorem amplitude_bounds (hu : t ≤ 1) : heatScale t ≤ amplitude t / 2 ∧
    32 * amplitude t ≤ 64 * exp (1/8) * heatScale t := by
  rw [amplitude_scale ht]
  have p := heatScale_pos ht
  have l : 1 ≤ exp (t/8) := one_le_exp (by positivity)
  have u : exp (t/8) ≤ exp (1/8) := exp_le_exp.mpr (by linarith)
  constructor <;> linarith only [mul_le_mul_of_nonneg_right l p.le,mul_le_mul_of_nonneg_right u p.le]

end KSVacuum.Physical.PW.Micro
