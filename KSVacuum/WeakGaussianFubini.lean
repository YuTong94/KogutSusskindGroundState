import KSVacuum.FreeIntervals

/-!
# Nonnegative disintegration with finite inner integrals
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

variable {Y Z : Type} [MeasureSpace Y] [MeasureSpace Z]
  [SigmaFinite (volume : Measure Z)] [SigmaFinite (volume : Measure Y)]

theorem disintegrate (F : Y × Z → ℝ) (h : Measurable F) (e : ∀ z, 0 ≤ F z)
    (s : ∀ y, Integrable (fun z => F (y,z))) :
    (∫ p, F p) = ∫ y, ∫ z, F (y,z) := by
  by_cases q : Integrable F
  · exact integral_prod F q
  rw [integral_undef q]
  symm
  apply integral_undef
  intro a
  apply q
  change Integrable F (volume.prod volume)
  rw [integrable_prod_iff h.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall s,?_⟩
  simp only [norm_of_nonneg (e _)]
  exact a

end KSVacuum.Weak.Gaussian
