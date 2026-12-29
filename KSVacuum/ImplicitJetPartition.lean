import KSVacuum.HessianChartSensitivity

/-!
# Bounds for all terms remaining after removal of the linear contribution in the chain rule
-/

noncomputable section
open Finset Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Jet

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : E → F} {g : F → Y} {x : E} {n : ℕ} {C B D A : ℝ}

theorem part_smaller (p : OrderedFinpartition n) (h : 1 < p.length) (i : Fin p.length) :
    p.partSize i < n := by
  let _ : Nontrivial (Fin p.length) := Fin.nontrivial_iff_two_le.mpr h
  obtain ⟨j,hj⟩ := exists_ne i
  have t : ¬Function.Surjective (p.emb i) := by
    intro e
    obtain ⟨a,u⟩ := e (p.emb j ⟨0,p.partSize_pos j⟩)
    exact p.emb_ne_emb_of_ne (Ne.symm hj) u
  simpa only [Fintype.card_fin] using
    Fintype.card_lt_of_injective_not_surjective _ (p.emb_strictMono i).injective t

theorem piece (p : OrderedFinpartition n) (hn : 0 < n)
    (a : 0 ≤ C) (b : 1 ≤ D)
    (zero : ‖iteratedFDeriv ℝ 1 g (f x)‖ = 0)
    (upper : ∀ j : ℕ, 1 < j → j ≤ n → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (prior : ∀ j : ℕ, 0 < j → j < n → ‖iteratedFDeriv ℝ j f x‖ ≤ D) :
    ‖(ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) p‖ ≤
      C * D^n := by
  refine (p.norm_compAlongOrderedFinpartition_le
    (iteratedFDeriv ℝ p.length g (f x)) (fun i => iteratedFDeriv ℝ (p.partSize i) f x)).trans ?_
  by_cases h : 1 < p.length
  · refine mul_le_mul (upper _ h p.length_le) ?_ (by positivity) a
    refine (prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg _)
      (fun i _ => prior _ (p.partSize_pos i) (part_smaller p h i))).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ b p.length_le
  · have e : p.length = 1 := by have := p.length_pos hn; omega
    have z : ‖iteratedFDeriv ℝ p.length g (f x)‖ = 0 := by rw [e,zero]
    rw [z,zero_mul]
    positivity

end KSVacuum.Hessian.Jet
