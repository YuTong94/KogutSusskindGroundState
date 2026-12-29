import KSVacuum.MicroHeatTail

/-!
# Comparing the free midpoint loss with the bridge density
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def bridgePrice := 16 * upperRatio * (216 * upperRatio)

def bridgeCost (T R : ℝ) := bridgePrice * exp (-(1/128)*R^2/T)

theorem bridgePrice_pos : 0 < bridgePrice := by
  have h := upperRatio_pos
  unfold bridgePrice
  positivity

theorem bridgeCost_pos (T R : ℝ) : 0 < bridgeCost T R :=
  mul_pos bridgePrice_pos (exp_pos _)

variable {s : ℝ} (hs : 0 < s)
include hs

theorem half_scale : heatScale s ≤ 4 * heatScale (2*s) := by
  have a : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
  have e : heatScale s = 2 * √2 * heatScale (2*s) := by
    rw [heatScale,heatScale,sqrt_mul (by positivity : (0:ℝ) ≤ 2)]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith only [a])
    (heatScale_pos (by positivity : 0 < 2*s)).le

theorem bridge_scale {R : ℝ} (u : 2*s ≤ 1) (p q : GroupQ)
    (h : geodesic p q ≤ R/32) :
    4 * upperRatio * heatScale s * endpointCost s (R/4) ≤
      bridgeCost (2*s) R * oneLink (2*s) p q := by
  have hs' : 0 < 2*s := by positivity
  have g := (geodesic_bounds p q).1
  have a : -(1/8)*(R/4)^2/s ≤ -(1/128)*R^2/(2*s) + -(9/2)*geodesic p q^2/(2*s) := by
    rw [← add_div,show -(1/8)*(R/4)^2/s = -(1/64)*R^2/(2*s) by ring]
    apply div_le_div_of_nonneg_right _ hs'.le
    nlinarith only [pow_le_pow_left₀ g h 2,sq_nonneg R]
  apply le_trans _ (mul_le_mul_of_nonneg_left (oneLink_bounds hs' u p q).1
    (bridgeCost_pos (2*s) R).le)
  have d := upperRatio_pos
  have e := heatScale_pos hs'
  have z := mul_le_mul (half_scale hs) (exp_le_exp.mpr a) (exp_pos _).le (by positivity)
  rw [exp_add] at z
  unfold bridgeCost bridgePrice endpointCost
  linear_combination 864 * upperRatio^2 * z

end KSVacuum.Physical.PW.Micro
