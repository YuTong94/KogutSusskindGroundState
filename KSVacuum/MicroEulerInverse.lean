import KSVacuum.MicroEulerFixed
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Invertibility of the velocity equation inside the contraction ball
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {𝕜 E P : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {r : ℝ} {x : E} {a : P} {T : P → E → E}

def residual (T : P → E → E) (b : P × E) := b.2 - T b.1 b.2

theorem one_minus (L : E →L[𝕜] E) (q : ‖L‖ < 1) :
    (ContinuousLinearMap.id 𝕜 E - L).IsInvertible := by
  obtain ⟨u,h⟩ := IsUnit.one_sub_of_norm_lt_one q
  exact ⟨ContinuousLinearEquiv.unitsEquiv 𝕜 E u,h⟩

omit [CompleteSpace E] in
theorem derivative_small {F : E → E}
    (w : Inside F r) (u : ‖x‖ < r) :
    ‖fderiv 𝕜 F x‖ < 1 := by
  have h : closedBall (0:E) r ∈ 𝓝 x := mem_of_superset
    (isOpen_ball.mem_nhds (show x ∈ ball (0:E) r by rwa [mem_ball,dist_zero_right]))
    ball_subset_closedBall
  exact (norm_fderiv_le_of_lipschitzOn 𝕜 h w.lipschitz).trans_lt (by norm_num)

theorem residual_invertible (w : Inside (T a) r) (u : ‖x‖ < r)
    (h : DifferentiableAt 𝕜 (Function.uncurry T) (a,x)) :
    (fderiv 𝕜 (residual T) (a,x) ∘L ContinuousLinearMap.inr 𝕜 P E).IsInvertible := by
  have g : DifferentiableAt 𝕜 (residual T) (a,x) := differentiableAt_snd.sub h
  have p : HasFDerivAt (fun y => y - T a y)
      (fderiv 𝕜 (residual T) (a,x) ∘L ContinuousLinearMap.inr 𝕜 P E) x :=
    g.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right a x)
  have f : DifferentiableAt 𝕜 (T a) x := (h.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right a x)).differentiableAt
  rw [p.unique ((hasFDerivAt_id x).sub f.hasFDerivAt)]
  exact one_minus _ (derivative_small (𝕜 := 𝕜) w u)

end KSVacuum.Physical.MicroEuler
