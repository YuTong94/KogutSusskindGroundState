import KSVacuum.KineticMetric

/-!
# Uniform one-link chart and radial cutoff constants

The fixed compact balls here are independent of N, m and the coupling.
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas MeasureTheory Set Metric Filter Topology
variable {d K C s t x : ℝ} {z : Residual N}

def logLink (d : ℝ) (z : Atlas.Color) := -Real.log (haarJac d z)

def shape (t : ℝ) := Real.cos (π/2 * Real.smoothTransition ((t-1)/3))

theorem shape_smooth : ContDiff ℝ 1 shape :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))).cos

structure Constants (d K C : ℝ) : Prop where
  box : LinkBox d
  log : LogBound K
  jac : ∀ z : Atlas.Color, ‖z‖ ≤ d/2 → ‖fderiv ℝ (logLink d) z‖ ≤ K
  radial : ∀ r : ℝ, r ∈ Icc (0:ℝ) 4 → ‖fderiv ℝ shape r‖ ≤ K
  large : 30000*K ≤ C
  reach : 100 ≤ C*d

theorem constants (h : LinkBox d) : ∃ K C, Constants d K C := by
  obtain ⟨B,hB⟩ := log_bound
  have a := h.pos
  have q : ContinuousOn (fderiv ℝ (logLink d)) (closedBall 0 (d/2)) := by
    intro y hy
    have e := mem_closedBall_zero_iff.mp hy
    exact ((h.log_smooth (show ‖y‖ < d by linarith) 1).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn q
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 4)).exists_bound_of_continuousOn
    (shape_smooth.continuous_fderiv (by norm_num)).continuousOn
  let K := max B (max D R)
  have b : B ≤ K := le_max_left _ _
  refine ⟨K,max (30000*K) (100/d),h,⟨hB.pos.trans b,hB.size.trans b,?_⟩,?_,?_,
    le_max_left _ _,(div_le_iff₀ a).mp (le_max_right _ _)⟩
  · intro y hy
    exact (hB.change y hy).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  · exact fun y hy => (hD y (mem_closedBall_zero_iff.mpr hy)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun y hy => (hR y hy).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem Constants.bound (u : Constants d K C) : 30000 ≤ C := by
  linarith only [u.log.pos,u.large]

theorem Constants.positive (u : Constants d K C) : 0 < K :=
  zero_lt_one.trans_le u.log.pos

end KSVacuum.Physical.Slice
