import KSVacuum.RectStarSolution

/-!
# Recenter the reserved links at their actual values before computing the Haar derivative
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}
variable (C : Coeff k) (Y : Angles) (j : Fin 6) (z : Sample k)

def recenter : Coeff k := fun j z => contribution C Y j z

@[simp] theorem recenter_zero : recenter C 0 = C := by
  funext j z
  simp [recenter,contribution]

theorem recenter_smooth :
    ContDiff ℝ ω (Function.uncurry (recenter (k := k))) :=
  contDiff_pi.mpr fun j => contDiff_pi.mpr fun z => contribution_smooth j z

theorem mean_recenter : mean (recenter C Y) 0 j = mean C Y j := by
  unfold mean contribution
  simp [recenter,contribution]

def derivative (C : Coeff k) := fderiv ℝ (equation C) 0

def jac (C : Coeff k) := (derivative C).det

theorem derivative_smooth (hk : 0 < k) : ContDiffAt ℝ ω (derivative (k := k)) 1 := by
  exact (system_smooth hk).fderiv (g := fun _ => 0) contDiffAt_const (by simp)

theorem derivative_flat (hk : 0 < k) : derivative (1 : Coeff k) = (linear k).toContinuousLinearMap :=
  (equation_deriv hk).fderiv

theorem jac_flat (hk : 0 < k) : jac (1 : Coeff k) = ((k:ℝ)⁻¹)^24 := by
  rw [jac,derivative_flat hk]
  exact linear_det k

theorem jac_cont (hk : 0 < k) : ContinuousAt (jac (k := k)) 1 :=
  ContinuousLinearMap.continuous_det.continuousAt.comp (derivative_smooth hk).continuousAt

theorem near_jac (hk : 0 < k) :
    ∀ᶠ C in 𝓝 (1 : Coeff k),
      ((k:ℝ)⁻¹)^24 / 2 < jac C ∧ jac C < 2 * ((k:ℝ)⁻¹)^24 := by
  have p : 0 < ((k:ℝ)⁻¹)^24 := by positivity
  have t := jac_cont hk
  exact (t.eventually (lt_mem_nhds (by rw [jac_flat hk]; linarith))).and
    (t.eventually (gt_mem_nhds (by rw [jac_flat hk]; linarith)))

end KSVacuum.Haar.Forest.Rect.StarBlock
