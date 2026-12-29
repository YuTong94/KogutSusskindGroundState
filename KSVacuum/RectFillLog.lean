import KSVacuum.RectFillMetric
import KSVacuum.HaarCoordinates

/-!
# An absolute Lipschitz constant for the smooth cutoff angle on all unit quaternions
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open Atlas Metric
open scoped Quaternion

theorem angle_lipschitz : ∃ K : ℝ, 0 < K ∧ ∀ g h : GroupQ, ‖angle g - angle h‖ ≤ K * dist g h := by
  let F : ℍ → Color := fun q i => component i q
  have s : ContDiff ℝ 1 F := contDiff_pi.mpr fun i => component_smooth i 1
  obtain ⟨K,c⟩ := s.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:ℍ) 1) (isCompact_closedBall _ _)
  have b (g : GroupQ) : reprQ g ∈ closedBall (0:ℍ) 1 := by simp [mem_closedBall,repr_unit]
  refine ⟨K+1,by positivity,fun g h => ?_⟩
  rw [dist_repr]
  exact (c.norm_sub_le (b g) (b h)).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

def logCost := Classical.choose angle_lipschitz

theorem logCost_pos : 0 < logCost := (Classical.choose_spec angle_lipschitz).1

theorem angle_bound (g h : GroupQ) : ‖angle (g*h⁻¹)‖ ≤ logCost * dist g h := by
  have q := (Classical.choose_spec angle_lipschitz).2 (g*h⁻¹) 1
  rwa [angle_one,sub_zero,end_dist] at q

theorem angle_recovers {g h : GroupQ} (q : dist g h < Chart.width/4) :
    rotate (angle (g*h⁻¹)) * h = g := by
  have p : gap (g*h⁻¹) < Chart.width/4 := by
    rw [← end_dist,dist_repr,map_one] at q
    exact q
  rw [rotate_angle p,inv_mul_cancel_right]

end KSVacuum.Haar.Forest.Rect
