import KSVacuum.MicroHeatBounds

/-!
# A common positive exponent for the spatial and temporal parts
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice
variable {a c : ℝ}

def exponent (c : ℝ) := min (c / 4) (1 / (64 * c))

theorem exponent_pos (hc : 0 < c) : 0 < exponent c := by unfold exponent; positivity

theorem exponent_spatial (c : ℝ) : 4 * exponent c ≤ c := by
  linarith only [show exponent c ≤ c/4 from min_le_left _ _]

theorem exponent_time (hc : 0 < c) : 64 * exponent c * c ≤ 1 := by
  have e : exponent c ≤ 1/(64*c) := min_le_right _ _
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 64*c)] at e
  linarith only [e]

def prefactor := 216 * upperRatio^2

theorem prefactor_big : upperRatio ≤ prefactor := by
  have h : 1 ≤ upperRatio := by
    unfold upperRatio
    linarith only [one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1/8)]
  unfold prefactor
  nlinarith only [h,sq_nonneg (upperRatio - 1)]

theorem prefactor_pos : 0 < prefactor := upperRatio_pos.trans_le prefactor_big

/-- The lesser of the two upper bounds is at most their geometric mean. -/
theorem average_upper {K R X Y D : ℝ} (d : 0 ≤ D)
    (p : K ≤ exp X * D) (q : K ≤ exp Y * D) (g : X + Y ≤ 2*R) : K ≤ exp R * D := by
  rcases le_total X Y with h|h
  · exact p.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [g,h])) d)
  exact q.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [g,h])) d)

theorem gain {S D : ℝ} (ha : 0 < a) (hc : 0 < c) (s : 0 ≤ S) (d : 0 ≤ D) :
    -(exponent c / a) * S + -(D / (a*c)) ≤
      2 * (-(exponent c / a) * (S / 4 + D / 2)) := by
  have h := exponent_pos hc
  have r : exponent c * c ≤ 1 := by linarith only [exponent_time hc]
  field_simp
  linarith only [mul_nonneg (mul_nonneg h.le hc.le) s,mul_le_mul_of_nonneg_right r d]

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
