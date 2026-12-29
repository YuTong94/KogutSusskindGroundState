import KSVacuum.ImplicitJetPartition

/-!
# Dimension-free Faà di Bruno bound for the nonlinear implicit remainder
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

def nonlinear (g : F → Y) (z : F) (w : F) := g w - fderiv ℝ g z w

theorem linear_high (L : F →L[ℝ] Y) (x : F) {j : ℕ} (h : 1 < j) :
    iteratedFDeriv ℝ j L x = 0 := by
  match j with
  | 0 | 1 => omega
  | j+2 =>
    ext v
    rw [iteratedFDeriv_succ_apply_right]
    simp [ContinuousLinearMap.fderiv,iteratedFDeriv_succ_const]

include hg in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem nonlinear_smooth : ContDiffAt ℝ n (nonlinear g (f x)) (f x) :=
  hg.sub (fderiv ℝ g (f x)).contDiff.contDiffAt

include hg hn in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem nonlinear_zero : ‖iteratedFDeriv ℝ 1 (nonlinear g (f x)) (f x)‖ = 0 := by
  have e := (hg.differentiableAt (by exact_mod_cast hn.ne')).hasFDerivAt
  have u : HasFDerivAt (nonlinear g (f x)) (0 : F →L[ℝ] Y) (f x) := by
    have m := e.sub (fderiv ℝ g (f x)).hasFDerivAt
    rw [sub_self] at m
    exact m
  rw [norm_iteratedFDeriv_one,u.fderiv,norm_zero]

include hg upper in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem nonlinear_high (j : ℕ) (h : 1 < j) (e : j ≤ n) :
    ‖iteratedFDeriv ℝ j (nonlinear g (f x)) (f x)‖ ≤ C := by
  rw [show nonlinear g (f x) = g - (fderiv ℝ g (f x) : F → Y) from rfl,
    iteratedFDeriv_sub_apply (hg.of_le (by exact_mod_cast e))
      (fderiv ℝ g (f x)).contDiff.contDiffAt,linear_high _ _ h,sub_zero]
  exact upper _ (by omega) e

def chainCost (n : ℕ) (C D : ℝ) := Fintype.card (OrderedFinpartition n) * (C * D^n)

include hn a b hf hg upper prior in
theorem nonlinear_bound :
    ‖iteratedFDeriv ℝ n (nonlinear g (f x) ∘ f) x‖ ≤ chainCost n C D := by
  rw [iteratedFDeriv_comp (nonlinear_smooth hg) hf le_rfl,FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ =>
    piece i hn a b (nonlinear_zero hn hg) (nonlinear_high hg upper) prior)).trans ?_)
  simp [chainCost]

end KSVacuum.Hessian.Jet
