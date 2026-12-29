import KSVacuum.VarianceRootProjections

/-!
# Uniform derivatives from a lower bound on the partial differential of an equation
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}

theorem vertical_lower (T : E × F →L[ℝ] H)
    (c : 0 ≤ C) (b : 0 ≤ B) (e : ‖T‖ ≤ C)
    (l : ∀ y, ‖y‖ ≤ B * ‖T (0,y)‖) (w : E × F) :
    ‖w‖ ≤ jointCost B C * (‖w.1‖ + ‖T w‖) := by
  have d : ‖T (w.1,0)‖ ≤ C * ‖w.1‖ := by
    apply (T.le_opNorm _).trans
    simpa using mul_le_mul_of_nonneg_right e (norm_nonneg w.1)
  have u : ‖T (0,w.2)‖ ≤ ‖T w‖ + C * ‖w.1‖ := by
    rw [show ((0,w.2) : E × F) = w - (w.1,0) by ext <;> simp,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl d)
  have p : ‖T w‖ + C * ‖w.1‖ ≤ (1+C) * (‖w.1‖ + ‖T w‖) := by
    nlinarith [mul_nonneg c (norm_nonneg (T w)),norm_nonneg w.1]
  rw [Prod.norm_def,jointCost,add_mul,one_mul,mul_assoc]
  exact max_le ((le_add_of_nonneg_right (norm_nonneg (T w))).trans
    (le_add_of_nonneg_right (by positivity)))
    (((l w.2).trans (mul_le_mul_of_nonneg_left (u.trans p) b)).trans
      (le_add_of_nonneg_left (by positivity)))

def implicitCost (K : ℕ → ℝ) (B C : ℝ) (n : ℕ) :=
  max C (Jet.graphCost (capCost n K) (jointCost B (capCost n K)) n)

theorem cost_implicit {g : E × F → H} (h : Costed K (z,u z) g)
    (s : ContDiffAt ℝ ∞ u z) (c : ‖u z‖ ≤ C) (b : 0 ≤ B)
    (d : ∀ᶠ x in 𝓝 z, g (x,u x) = 0)
    (l : ∀ y, ‖y‖ ≤ B * ‖fderiv ℝ (fun v => g (z,v)) (u z) y‖) :
    Costed (implicitCost K B C) z u := by
  refine ⟨s,fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero]
    exact c.trans (le_max_left ..)
  have t : 0 < n := Nat.pos_of_ne_zero hn
  let F₀ := fun x => (x,u x)
  have a := cap_cost_nonneg K n
  have y : ∀ j : ℕ, 0 < j → j ≤ n → ‖iteratedFDeriv ℝ j g (F₀ z)‖ ≤ capCost n K :=
    fun j _ e => (h.bound j).trans (cap_cost K e)
  have e := y 1 zero_lt_one t
  rw [norm_iteratedFDeriv_one] at e
  have v := (h.smooth.differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right z (u z))
  have i : ∀ y, ‖y‖ ≤ B * ‖fderiv ℝ g (F₀ z) (0,y)‖ := by
    intro w
    have f := l w
    change ‖w‖ ≤ B * ‖fderiv ℝ (g ∘ fun x => (z,x)) (u z) w‖ at f
    rw [v.fderiv] at f
    exact f
  have m : ContDiffAt ℝ ∞ F₀ z := contDiffAt_id.prodMk s
  have q : 0 ≤ jointCost B (capCost n K) := by unfold jointCost; positivity
  have p := Jet.graph_bound a q (m.of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)) (h.smooth.of_le (by simp))
    y d (fun _ => rfl) (vertical_lower _ a b e i) _ t le_rfl
  have f₀ : Costed (fun j => ‖iteratedFDeriv ℝ j F₀ z‖) z F₀ := ⟨m,fun _ => le_rfl⟩
  exact ((f₀.post (ContinuousLinearMap.snd ℝ E F) snd_cost).bound n).trans
    (p.trans (le_max_right ..))

end KSVacuum.Perturbed.Variance.Roots
