import KSVacuum.ImplicitJetStep

/-!
# Uniform derivative bounds of every fixed order for an implicitly defined graph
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

def graphCost (C A : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => max (graphCost C A n) (A * (1 + chainCost (n+1) C (graphCost C A n)))

theorem graphCost_large (C A : ℝ) (n : ℕ) : 1 ≤ graphCost C A n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

include a l hf hg upper eq proj lower in
theorem graph_bound :
    ∀ j : ℕ, 0 < j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ graphCost C A n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have d := ih (hf.of_le (by simp)) (hg.of_le (by simp))
      (fun j u v => upper j u (by omega))
    intro j u v
    rcases Nat.eq_or_lt_of_le v with e | e
    · subst j
      exact (graph_step (Nat.succ_pos _) a (graphCost_large C A n) l hf hg upper
        (fun i p t => d i p (by omega)) eq proj lower).trans (le_max_right _ _)
    · exact (d j u (by omega)).trans (le_max_left _ _)

end KSVacuum.Hessian.Jet
