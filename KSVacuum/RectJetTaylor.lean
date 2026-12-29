import KSVacuum.RectJetBounds
import Mathlib.Analysis.Calculus.Taylor

/-!
# Extracting a true second derivative from the normalized flat limit
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Metric
variable {f : ℝ → ℝ} {L : ℝ}

theorem flat_taylor (a : f 0 = 0) (p : HasDerivAt f 0 0)
    {S : Set ℝ} (o : IsOpen S) (b : 0 ∈ S) (t : ℝ) :
    taylorWithinEval f 2 S 0 t = t^2 * (iteratedDeriv 2 f 0 / 2) := by
  rw [taylorWithinEval_succ f 1,taylorWithinEval_succ f 0,taylor_within_zero_eval,
    iteratedDerivWithin_of_isOpen (n := 1) o b,iteratedDerivWithin_of_isOpen (n := 2) o b,
    iteratedDeriv_one,p.deriv,a]
  norm_num [smul_eq_mul]
  ring

theorem flat_second (h : ContDiffAt ℝ 2 f 0) (a : f 0 = 0) (p : HasDerivAt f 0 0)
    (r : Tendsto (fun t : ℝ => t⁻¹^2 * f t) (𝓝[≠] 0) (𝓝 L)) :
    iteratedDeriv 2 f 0 = 2*L := by
  obtain ⟨S,b,k⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨ε,w,e⟩ := Metric.mem_nhds_iff.mp b
  have u := Real.taylor_tendsto (n := 2) (convex_ball (0:ℝ) ε)
    (mem_ball_self w) (k.mono e)
  rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ w)] at u
  have t : Tendsto (fun t : ℝ => t⁻¹^2 * f t - iteratedDeriv 2 f 0 / 2) (𝓝[≠] 0) (𝓝 0) := by
    refine (u.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have d : t ≠ 0 := ht
    rw [flat_taylor a p isOpen_ball (mem_ball_self w),sub_zero]
    field_simp
  have q := tendsto_nhds_unique t (r.sub_const (iteratedDeriv 2 f 0 / 2))
  linarith only [q]

end KSVacuum.Haar.Forest.Rect.Jets
