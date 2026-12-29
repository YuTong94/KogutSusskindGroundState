import KSVacuum.ImplicitJetNonlinear

/-!
# Isolating the highest derivative of a solution of a nonlinear equation
-/

noncomputable section
open Finset Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Jet

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : E → F} {g : F → Y} {x : E} {n : ℕ} {C B D A : ℝ}
variable (hn : 0 < n) (a : 0 ≤ C) (b : 1 ≤ D)
  (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
  (upper : ∀ j : ℕ, 0 < j → j ≤ n → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
  (prior : ∀ j : ℕ, 0 < j → j < n → ‖iteratedFDeriv ℝ j f x‖ ≤ D)

include hn a b hf hg upper prior in
theorem residual_bound (q : g ∘ f =ᶠ[𝓝 x] (fun _ => (0:Y))) :
    ‖(fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x)‖ ≤
      chainCost n C D := by
  have e : nonlinear g (f x) ∘ f =ᶠ[𝓝 x] -((fderiv ℝ g (f x)) ∘ f) := by
    filter_upwards [q] with y h
    change g (f y) = 0 at h
    simp only [nonlinear,Function.comp_apply,Pi.neg_apply,h,zero_sub]
  have t := nonlinear_bound hn a b hf hg upper prior
  rwa [(e.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_neg_apply,norm_neg,
    ContinuousLinearMap.iteratedFDeriv_comp_left _ hf le_rfl] at t

include hn in
theorem identity_bound :
    ‖iteratedFDeriv ℝ n (id : E → E) x‖ ≤ 1 := by
  let L := ContinuousLinearMap.id ℝ E
  change ‖iteratedFDeriv ℝ n L x‖ ≤ 1
  by_cases t : 1 < n
  · rw [linear_high _ _ t,norm_zero]
    exact zero_le_one
  · have h : n = 1 := by omega
    rw [h,norm_iteratedFDeriv_one,L.fderiv]
    exact L.opNorm_le_bound zero_le_one (fun y => by simp [L])

theorem chainCost_nonneg (n : ℕ) (a : 0 ≤ C) (b : 1 ≤ D) :
    0 ≤ chainCost n C D := by unfold chainCost; positivity

end KSVacuum.Hessian.Jet
