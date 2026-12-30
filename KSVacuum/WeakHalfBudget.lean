import KSVacuum.WeakHalfScale

/-!
# Length and remainder bounds on the specified logarithmic chart
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab
open TimeRing Mesh.RunPlan Mesh.MicroSlice
open Weak Twisted

namespace ThermalCost
variable {m : ℕ} {c : ℝ} (v : Mesh.MicroSlice.Parameters m c) (θ : Oscillator.Threshold)
variable {N L : ℕ} {hm : 1 < m} {x b V : ℝ} (g : GridAt m hm N x b L)
  (w : ChartScale m) (hx : 0 < x) (hu : x ≤ 1) (hr : 1 ≤ R x)
  (h : 0 ≤ V) (u : V ≤ vertices m c θ*R x^6)
  (degree : 32 ≤ w.k) (price : required v θ ≤ w.C)

include hr u price in
theorem length_bound : wordPrice v.β (scale c)*V ≤ w.C*R x^w.k := by
  have r := zero_lt_one.trans_le hr
  calc
    _ ≤ wordPrice v.β (scale c)*(vertices m c θ*R x^6) :=
      mul_le_mul_of_nonneg_left u (wordPrice_nonneg ..)
    _ = words v θ*R x^6 := by rw [words,mul_assoc]
    _ ≤ _ := mul_le_mul ((words_le v θ).trans price)
      (pow_le_pow_right₀ hr (by have := w.degree; omega)) (by positivity) w.positive.le

include g hx hu hr h u degree price in
theorem residual_bound :
    wordResidual v.α v.A (scale c) v.β (baseCharge v*V*b^4) V b
      (4*Real.pi*(L:ℝ)^4*x^Weak.η) ≤ w.remainder x/2 := by
  have r := zero_lt_one.trans_le hr
  refine (scaled v θ g hx hu hr h u).trans ?_
  rw [ChartScale.remainder,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ = (2*combined v θ)*R x^32*x^leftover := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul ((combined_le v θ).trans price) (pow_le_pow_right₀ hr degree)
        (by positivity) w.positive.le) (by positivity)

end ThermalCost

end KSVacuum.Haar.Forest.Rect.Slices
