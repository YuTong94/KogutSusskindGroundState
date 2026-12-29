import KSVacuum.VariancePath

/-!
# Uniform finite-volume majorants by compactness in both time and field
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

theorem uniform_bound {E : Type} [NormedAddCommGroup E] {F : ℝ → (I → ℝ) → E}
    (v : CompactRange p) (c : Continuous (Function.uncurry F))
    (a : ∀ t x, F t x = F t (p x)) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, ‖F t x‖ ≤ B := by
  obtain ⟨R,r⟩ := v
  obtain ⟨B,b⟩ := (isCompact_Icc.prod (isCompact_closedBall _ R)).exists_bound_of_continuousOn
    (c.continuousOn (s := Set.Icc (0:ℝ) 1 ×ˢ _))
  refine ⟨|B|,abs_nonneg _,fun t ht x => ?_⟩
  rw [a t x]
  exact (b (t,p x) ⟨ht,r x⟩).trans (le_abs_self B)

theorem family_bound {F : ℝ → (I → ℝ) → ℝ} (v : CompactRange p)
    (c : Continuous (Function.uncurry F)) (h : ∀ t, Regular p (F t)) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, |F t x| ≤ B := by
  simp only [← Real.norm_eq_abs]
  apply uniform_bound v c
  intro t x
  simpa using ((h t).local_eq x).eq_of_nhds

theorem partial_cont {F : ℝ → (I → ℝ) → ℝ}
    (h : ContDiff ℝ ∞ (Function.uncurry F)) :
    Continuous (Function.uncurry (fun t => fderiv ℝ (F t))) := by
  have a : ContDiff ℝ ∞ (Function.uncurry (fun v : ℝ × (I → ℝ) => F v.1)) :=
    h.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (a.fderiv (n := ∞) contDiff_snd (by simp)).continuous

theorem family_derivative_bound {F : ℝ → (I → ℝ) → ℝ} (v : CompactRange p)
    (c : ContDiff ℝ ∞ (Function.uncurry F)) (h : ∀ t, Regular p (F t)) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, ‖fderiv ℝ (F t) x‖ ≤ B := by
  apply uniform_bound v (partial_cont c)
  intro t x
  have d := ((h t).local_eq x).fderiv_eq (𝕜 := ℝ)
  simpa only [fderiv_comp_add_left,add_zero] using d

end KSVacuum.Perturbed.Variance
