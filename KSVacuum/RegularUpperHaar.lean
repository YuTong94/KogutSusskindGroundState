import KSVacuum.HaarLinkChart
import KSVacuum.RectMarginRound

/-!
# A cubic lower bound on the Haar probability of a small quaternion ball
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas MeasureTheory.Measure
open scoped ENNReal

def ballFactor (d : ℝ) :=
  (linkScale d / 2) * MeasureTheory.volume.real (ball (0 : Color) 1) / 27

variable {d r : ℝ} (w : LinkBox d)
include w

theorem ballFactor_pos : 0 < ballFactor d := by
  have u : 0 < MeasureTheory.volume.real (ball (0 : Color) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have a := w.scale_pos
  unfold ballFactor
  positivity

theorem haar_chord_ball (p : 0 < r) (q : r ≤ 3*d) :
    ballFactor d * r^3 ≤ probability.real (closedBall (1 : GroupQ) r) := by
  let D := closedBall (1 : GroupQ) r
  let B := ball (0 : Color) (r/3)
  have x : B ⊆ rotate ⁻¹' D ∩ ball 0 d := by
    intro v b
    have e := mem_ball_zero_iff.mp b
    refine ⟨mem_closedBall.mpr ?_,mem_ball_zero_iff.mpr (by linarith)⟩
    rw [dist_repr,map_one]
    exact (rotate_gap v).trans (by linarith)
  have e : (∫⁻ _ in B, ENNReal.ofReal (linkScale d/2) ∂MeasureTheory.volume) ≤
      probability D := by
    refine le_trans ?_ (measure_mono (Set.inter_subset_left (s := D) (t := patch d)))
    rw [← w.local_measure (A := D) measurableSet_closedBall,linkMeasure,withDensity_apply _
      (continuous_rotate.measurable measurableSet_closedBall),
      Measure.restrict_restrict (continuous_rotate.measurable measurableSet_closedBall)]
    refine le_trans ?_ (lintegral_mono_set x)
    apply setLIntegral_mono' measurableSet_ball
    intro v h
    have a := (w.lower v (mem_ball_zero_iff.mp (x h).2)).le
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [haarJac,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left a w.scale_pos.le)
  have b := ENNReal.toReal_mono (measure_ne_top _ _) e
  have c : Module.finrank ℝ Color = 3 := by simp [Color]
  rw [setLIntegral_const,ENNReal.toReal_mul,ENNReal.toReal_ofReal (half_pos w.scale_pos).le] at b
  unfold B at b
  rw [addHaar_ball _ _ (by positivity : 0 ≤ r/3),c,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (r/3)^3)] at b
  unfold ballFactor Measure.real
  exact le_trans (le_of_eq (by ring)) b

end KSVacuum.Haar.Forest.Rect.Mesh
