import KSVacuum.ImplicitJetEquation

/-!
# A dimension-independent induction step for the implicit graph
-/

noncomputable section
open Finset Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Jet

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : E → E × F} {g : E × F → Y} {x : E} {n : ℕ} {C B D A : ℝ}
variable (hn : 0 < n) (a : 0 ≤ C) (b : 1 ≤ D) (l : 0 ≤ A)
  (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
  (upper : ∀ j : ℕ, 0 < j → j ≤ n → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
  (prior : ∀ j : ℕ, 0 < j → j < n → ‖iteratedFDeriv ℝ j f x‖ ≤ D)
  (eq : g ∘ f =ᶠ[𝓝 x] (fun _ => (0:Y)))
  (proj : ∀ e, (f e).1 = e)
  (lower : ∀ z : E × F, ‖z‖ ≤ A * (‖z.1‖ + ‖fderiv ℝ g (f x) z‖))

include hn hf proj in
theorem first_projection :
    ‖(ContinuousLinearMap.fst ℝ E F).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x)‖ ≤ 1 := by
  rw [← ContinuousLinearMap.iteratedFDeriv_comp_left _ hf le_rfl,
    show (ContinuousLinearMap.fst ℝ E F) ∘ f = id from funext proj]
  exact identity_bound hn

include hn a b l hf hg upper prior eq proj lower in
theorem graph_step :
    ‖iteratedFDeriv ℝ n f x‖ ≤ A * (1 + chainCost n C D) := by
  have p := first_projection hn hf proj
  have q := residual_bound hn a b hf hg upper prior eq
  have r := chainCost_nonneg n a b
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => (lower _).trans ?_
  have proj_bound := (ContinuousLinearMap.fst ℝ E F).compContinuousMultilinearMap
    (iteratedFDeriv ℝ n f x) |>.le_opNorm v
  have lin_bound := (fderiv ℝ g (f x)).compContinuousMultilinearMap
    (iteratedFDeriv ℝ n f x) |>.le_opNorm v
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (proj_bound.trans (mul_le_mul_of_nonneg_right p (by positivity)))
    (lin_bound.trans (mul_le_mul_of_nonneg_right q (by positivity)))) l

end KSVacuum.Hessian.Jet
