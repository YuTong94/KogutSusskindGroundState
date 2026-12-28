import KSVacuum.NeumannDominate

/-!
# Transport of source events and a target acceptance test
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable [Fintype I] {B : Box I} {U : Fn I} {A : Set (I → ℝ)}
  {D L : ℝ} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → Pins p → ℝ}

theorem Box.pass_event (hA : MeasurableSet A) (hf : Measurable f)
    (dom : discount D • ν.map f ≤ (B.law U).map (project p))
    (accept : ∀ᵐ z ∂ν, discount L ≤ B.sectionMass p U A (f z))
    {F : Set (Pins p → ℝ)} (hF : MeasurableSet F) :
    discount D * (discount L * ν.map f F) ≤ B.law U (project p ⁻¹' F ∩ A) := by
  rw [Measure.map_apply hf hF, ← setLIntegral_const, ← lintegral_indicator (hf hF)]
  apply B.pass p U (((project_measurable p) hF).inter hA) hf dom
  filter_upwards [accept] with z hz
  by_cases k : z ∈ f ⁻¹' F
  · rw [Set.indicator_of_mem k]
    refine hz.trans (measure_mono ?_)
    intro y hy
    exact ⟨show project p (join p (f z) y) ∈ F from by rw [project_join]; exact k,hy⟩
  · rw [Set.indicator_of_notMem k]
    exact bot_le

omit [DecidablePred p] [Fintype I] in
theorem restrict_source {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g : Ω → X} {S : Set Ω} (hg : Measurable g) (dom : discount D • ν.map g ≤ μ) :
    discount D • (ν.restrict S).map g ≤ μ := by
  intro E
  apply le_trans _ (dom E)
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (Measure.map_mono Measure.restrict_le_self hg E) _

end KSVacuum.Neumann
