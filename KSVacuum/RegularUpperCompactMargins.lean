import KSVacuum.RegularUpperCompactTaper
import KSVacuum.RegularUpperCompactLengths

/-!
# The coarse cell scale stays below every period
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

namespace FixedStop
variable {ρ U : ℝ} {D : ℕ}

theorem cell_length (b₀ : 0 < b) (f : 0 < U) (p : 0 < ρ)
    (d : (D:ℝ)^2 * (ρ*b) ≤ 1) (s : 400*b ≤ ρ*U^2) :
    20*D*b ≤ U := by
  have q : (20*D*b)^2*ρ ≤ U^2*ρ := by
    calc
      _ = 400*b*((D:ℝ)^2*(ρ*b)) := by ring
      _ ≤ 400*b := mul_le_of_le_one_right (by positivity) d
      _ ≤ U^2*ρ := s.trans_eq (mul_comm ..)
  exact le_of_sq_le_sq (le_of_mul_le_mul_right q p) f.le

theorem frame_zone (h : 0 < x₀) (hc : 0 < c) (p : 0 < ρ) :
    Weak.small fun y => 400*y ≤ ρ * floorLength x₀ c ^ 2 := by
  have positive := floor_pos h hc
  refine ⟨min (1/2) (ρ*floorLength x₀ c ^ 2 / 400),by positivity,
    (min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro y _ e
  linarith only [e.trans (min_le_right _ _)]

theorem below_count (b₀ : 0 < b) (h : 20*D*b ≤ U) (v : U < l*b) : 20*D < l := by
  exact_mod_cast lt_of_mul_lt_mul_right (h.trans_lt v) b₀.le

end FixedStop

namespace FixedStop
open MicroSlice.Tile
variable {a : FixedStop m N x y} {k r : ℕ} (s : a.Clock k c t)
  (h : Zone x₀ c y) (l₀ : x₀ ≤ x) (l₁ : x ≤ X)
  (p : 2 ≤ r) (u' : r ≤ 4)

variable {ρ : ℝ}
include s h l₀ l₁ p u'

theorem Clock.fit (pρ : 0 < ρ) (g : ρ ≤ 1)
    (u : 400*y ≤ ρ * floorLength x₀ c ^ 2) :
    let D := cells (threshold ρ a.b)
    20*D < a.q ∧ 20*D < r*k := by
  have e := s.lengths h l₀ l₁ p u'
  have v := floor_pos h.start h.time
  have w := a.cut.le.trans h.cap
  have q := angle_scaled a.cut.pos w pρ g
  have d := (cell_scale (threshold_pos pρ a.cut.pos) (q.2.trans (angle_bounds a.cut.pos w).2)).2.1
  have f := cell_length a.cut.pos v pρ
    ((mul_le_mul_of_nonneg_left q.1 (sq_nonneg _)).trans d)
    ((mul_le_mul_of_nonneg_left a.cut.le (by norm_num : (0:ℝ) ≤ 400)).trans u)
  exact ⟨below_count a.cut.pos f (by linarith only [v,e.1]),
    below_count a.cut.pos f (by linarith only [v,e.2.2.1])⟩

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
