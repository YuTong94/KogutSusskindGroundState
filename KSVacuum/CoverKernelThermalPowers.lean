import KSVacuum.CoverKernelFinePair

/-!
# The powers of x and log(1/x) in the terminal Taylor error
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices

namespace ThermalCost
open Weak
variable {m N L : ℕ} {hm : 1 < m} {x b : ℝ}
  (g : GridAt m hm N x b L) (hx : 0 < x) (hr : 1 ≤ R x)

include g hx hr

theorem spacing : b ≤ x :=
  g.cut.le.trans (div_le_self hx.le (one_le_pow₀ hr))

theorem fourth (u : x ≤ 1) : b^4 ≤ x^leftover := by
  have t := spacing g hx hr
  have p := g.cut.pos
  refine (pow_le_pow_left₀ p.le t 4).trans ?_
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge hx u (by norm_num [leftover])

/-- Cubic error divided by the terminal spacing. The factor x from the
three angles cancels the small denominator, leaving exactly x^(47/100). -/
theorem cubic :
    (4*π*(L:ℝ)^4*x^Weak.η)^3 / b ≤
      (4*π*(m:ℝ)^4)^3*m * R x^26 * x^leftover := by
  have r : 0 < R x := zero_lt_one.trans_le hr
  have hb := g.cut.pos
  have e : (x^Weak.η)^3 = x^leftover*x := by
    rw [← rpow_mul_natCast hx.le,show Weak.η * ((3:ℕ):ℝ) = leftover+1 by
      norm_num [Weak.η,leftover],rpow_add hx,rpow_one]
  have l : 4*π*(L:ℝ)^4*x^Weak.η ≤ 4*π*(m:ℝ)^4*R x^8*x^Weak.η := by
    calc
      _ ≤ 4*π*((m:ℝ)*R x^2)^4*x^Weak.η := by have := g.count; gcongr
      _ = _ := by ring
  rw [div_le_iff₀ hb]
  calc
    _ ≤ (4*π*(m:ℝ)^4*R x^8*x^Weak.η)^3 := by gcongr
    _ = (4*π*(m:ℝ)^4)^3*R x^24*x^leftover*x := by
      rw [mul_pow _ (x^Weak.η),mul_pow _ (R x^8),e]
      ring
    _ ≤ (4*π*(m:ℝ)^4)^3*R x^24*x^leftover*(b*m*R x^2) :=
      mul_le_mul_of_nonneg_left g.lower.le (by positivity)
    _ = _ := by ring

end ThermalCost

end KSVacuum.Haar.Forest.Rect.Slices
