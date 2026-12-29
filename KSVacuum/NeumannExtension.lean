import KSVacuum.HessianChartFrame
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Extending a twice differentiable function past a strictly smaller cube
-/

noncomputable section
open Filter Topology Metric
open scoped Classical ContDiff NNReal
namespace KSVacuum.Neumann

open Hessian Hessian.Coordinates
variable {I : Type} [Fintype I] [DecidableEq I] {R : ℝ} {f : (I → ℝ) → ℝ}
variable {S : ℝ}

omit [DecidableEq I] in
theorem smooth_extension (p : 0 < R) (q : R < S)
    (d : ∀ x ∈ closedBall 0 S, ContDiffAt ℝ 2 f x) :
    ∃ g : (I → ℝ) → ℝ, ContDiff ℝ 2 g ∧ ∀ x ∈ closedBall 0 R,
      g =ᶠ[𝓝 x] f := by
  obtain ⟨r,l,u⟩ := exists_between q
  let b : ContDiffBump (0 : I → ℝ) := ⟨r,S,p.trans l,u⟩
  let j := fun x => b x • x
  have v : ContDiff ℝ 2 j := b.contDiff.smul contDiff_id
  have range (x) : j x ∈ closedBall 0 S := by
    rw [mem_closedBall,dist_zero_right]
    rcases lt_or_ge ‖x‖ S with h|h
    · unfold j
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h.le
    have a : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact h)
    rw [show j x = 0 by simp [j,a],norm_zero]
    exact (p.trans q).le
  refine ⟨f ∘ j,contDiff_iff_contDiffAt.mpr (fun x =>
    (d _ (range x)).comp x v.contDiffAt),?_⟩
  intro x hx
  filter_upwards [b.eventuallyEq_one_of_mem_ball (closedBall_subset_ball l hx)] with y hy
  change b y = 1 at hy
  simp only [Function.comp_apply,j,hy,one_smul]

end KSVacuum.Neumann
