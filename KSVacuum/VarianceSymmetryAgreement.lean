import KSVacuum.VarianceSymmetryPeriods

/-!
# Equality of limits along exponentially close sequences of periods
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series

theorem limit_equal_of_exp {F G : ℕ → ℝ} {x y δ E : ℝ}
    (p : 0 < δ) (a : Tendsto F atTop (𝓝 x)) (b : Tendsto G atTop (𝓝 y))
    (h : ∀ᶠ i : ℕ in atTop, |F i - G i| ≤ E * exp (-δ * i)) : x = y := by
  have t : Tendsto (fun n : ℕ => -δ * (n:ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos p)
  have c : Tendsto (fun i : ℕ => E * exp (-δ * i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp t).const_mul E
  have v := le_of_tendsto_of_tendsto (a.sub b).abs c h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm v (abs_nonneg _)))

theorem limitEntries_eq_of_close {F G : ℕ → Entries} {δ E : ℝ} (p : 0 < δ)
    (a : EntryLimit atTop F (limitEntries atTop F)) (b : EntryLimit atTop G (limitEntries atTop G))
    (h : ∀ i, EntryClose (F i) (G i) i δ E) : limitEntries atTop F = limitEntries atTop G := by
  funext j d v q
  by_cases u : Local.Listed j d ∧ (j,d) ≠ (0,2)
  · refine limit_equal_of_exp (E := E) p (a j d u.1 u.2 v q) (b j d u.1 u.2 v q) ?_
    exact (eventually_ge_atTop (reach v q)).mono fun i t => h i j d u.1 u.2 v q t
  simp only [limitEntries,ite_eq_right u]

end KSVacuum.Haar.Forest.Rect.Mesh
