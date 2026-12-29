import KSVacuum.RectJetFactors

/-!
# One compact derivative bound per pitch and per requested order
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset Atlas StarBlock Mesh Metric
variable {k r : ℕ} (w : Window k) (p : Port) {C D : ℝ}

theorem bounds (r : ℕ) : ∃ C, Bounds w r C := by
  have z : IsCompact (region w) := isCompact_closedBall _ _
  choose M h using fun p => uniform z fun _ h => correction_smooth (r := r) w p h
  obtain ⟨K,a⟩ := uniform z fun _ h => starLog_smooth (r := r) w h
  obtain ⟨L,b⟩ := uniform (isCompact_closedBall (0:Color) (w.free/2))
    fun x h => single_smooth (r := r) w ((show ‖x‖ ≤ w.free/2 by
      rwa [mem_closedBall,dist_zero_right] at h).trans_lt (half_lt_self w.box.pos))
  obtain ⟨Q,c⟩ := uniform (f := rotation) (isCompact_closedBall (0:Color) 1)
    (fun x _ => (show ContDiffAt ℝ r rotation x from rotate_smooth r x))
  let T := ∑ p, M p
  refine ⟨max (max T K) (max L Q),fun p => (h p).mono ?_,a.mono ?_,b.mono ?_,c.mono ?_⟩
  · exact (single_le_sum (f := M) (fun j _ => zero_le_one.trans (h j).large) (mem_univ p)).trans
      ((le_max_left T K).trans (le_max_left _ _))
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  exact (le_max_right _ _).trans (le_max_right _ _)

def prefactor (r : ℕ) (C : ℝ) := max 1 (r.factorial*C)

theorem prefactor_ge (r : ℕ) (C : ℝ) : 1 ≤ prefactor r C := le_max_left _ _

theorem prefactor_pos (r : ℕ) (C : ℝ) : 0 < prefactor r C := zero_lt_one.trans_le (prefactor_ge _ _)

end KSVacuum.Haar.Forest.Rect.Jets
