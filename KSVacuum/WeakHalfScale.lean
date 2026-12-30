import KSVacuum.WeakHalfPrices
import KSVacuum.WeakHalfResidual

/-!
# Absorbing all three terminal remainder contributions with degree thirty-two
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

variable {a c W V Y b x d t z : ℝ}

private theorem short_scale (h : 0 ≤ V) (u : V ≤ Y*R x^6)
    (q : 1 ≤ R x) (s : 0 ≤ Y) (hx : 0 < x) (e : b^4 ≤ x^leftover)
    (r : b^leftover ≤ x^leftover) (p : 0 ≤ z) :
    a * V * b^4 + z * V * b^leftover ≤ (|a| + z)*Y * R x^32 * x^leftover := by
  have y := zero_lt_one.trans_le q
  calc
    _ ≤ |a| * V*x^leftover + z*V*x^leftover := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) h)
          e (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left r (by positivity)
    _ = (|a|+z)*V*x^leftover := by ring
    _ ≤ (|a|+z)*(Y*R x^6)*x^leftover := by gcongr
    _ = (|a|+z)*Y*R x^6*x^leftover := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem cubic_scale (h : 0 ≤ V) (u : V ≤ Y*R x^6)
    (hb : 0 < b) (pw : 0 ≤ W)
    (k : d^3 / b ≤ t * R x^26 * x^leftover) (hd : 0 ≤ d) :
    (W*V)*(cutPrice*d^3)/b ≤ W*Y*cutPrice*t*R x^32*x^leftover := by
  have p := cutPrice_nonneg
  calc
    _ = W*V*cutPrice*(d^3 / b) := by ring
    _ ≤ W*(Y*R x^6)*cutPrice*(t * R x^26 * x^leftover) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u pw) p)
        k (by positivity) (mul_nonneg (mul_nonneg pw (h.trans u)) p)
    _ = _ := by ring

variable {m : ℕ} {c : ℝ} (v : Mesh.MicroSlice.Parameters m c) (θ : Oscillator.Threshold)
variable {N L : ℕ} {hm : 1 < m} (g : GridAt m hm N x b L) (hx : 0 < x)
  (hu : x ≤ 1) (hr : 1 ≤ R x) (h : 0 ≤ V) (u : V ≤ vertices m c θ*R x^6)
include g hx hu hr h u

theorem scaled :
    wordResidual v.α v.A (scale c) v.β (baseCharge v*V*b^4) V b
      (4*Real.pi*(L:ℝ)^4*x^Weak.η) ≤ combined v θ*R x^32*x^leftover := by
  have hb := g.cut.pos
  have s := spacing g hx hr
  have e : b^leftover ≤ x^leftover :=
    Real.rpow_le_rpow hb.le s (by unfold leftover; norm_num)
  rw [combined,add_mul _ _ (_ ^ 32),add_mul _ _ (_ ^ leftover)]
  exact add_le_add (short_scale h u hr (vertices_nonneg θ v.time)
    hx (fourth g hx hr hu) e (terminalPrice_nonneg ..))
      (cubic_scale h u hb (wordPrice_nonneg ..) (cubic g hx hr) (by positivity))

end ThermalCost

end KSVacuum.Haar.Forest.Rect.Slices
