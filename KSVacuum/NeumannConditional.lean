import KSVacuum.NeumannPass

/-!
# Comparing two pin laws with separate source measures
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable (q : Free p → Prop) [DecidablePred q]
variable [Fintype I] {B : Box I} {U : Fn I} {T : Set (I → ℝ)}
  {D E L : ℝ} {μ ν : Measure (I → ℝ)} {x : Pins p → ℝ}
  {S : Set ((Pins q → ℝ) × (Pins p → ℝ))}

/-- Left band after the right band has been fixed. -/
structure Conditional (B : Box I) (U : Fn I) (T : Set (I → ℝ))
    (ν : Measure (I → ℝ)) (x : Pins p → ℝ) (E L : ℝ) : Prop where
  left_dom : discount E • ν.map (left p q) ≤ (B.given p U x).map (project q)
  accept : ∀ᵐ w ∂ν, discount L ≤ ((B.rest p).given q (sectionFree p x U) (left p q w))
    (assemble p q x (left p q w) ⁻¹' T)

theorem Conditional.section_le (h : Conditional p q B U T ν x E L)
    (hT : MeasurableSet T) (hS : MeasurableSet S) :
    discount E * (discount L * (ν.map (left p q)) ((fun y => (y,x)) ⁻¹' S)) ≤
      B.sectionMass p U (pair p q ⁻¹' S ∩ T) x := by
  have d := h.left_dom
  rw [Box.given_eq] at d
  have f : join p x ⁻¹' (pair p q ⁻¹' S ∩ T) =
      project q ⁻¹' ((fun y => (y,x)) ⁻¹' S) ∩ join p x ⁻¹' T := by
    ext z
    simp [pair,left]
  rw [Box.sectionMass, Box.given_eq, f]
  exact Box.pass_event q ((join_right p x).measurable hT) (left_measurable p q)
    d h.accept ((measurable_id.prodMk measurable_const) hS)

/-- The measures of the two sources can already be restricted to their own
regularity tests. No measurability of the set of valid comparisons is needed. -/
structure Match (B : Box I) (U : Fn I) (T : Set (I → ℝ))
    (ν μ : Measure (I → ℝ)) (D E L : ℝ) : Prop where
  right_dom : discount D • μ.map (project p) ≤ (B.law U).map (project p)
  cond : ∀ᵐ z ∂μ, Conditional p q B U T ν (project p z) E L

theorem Match.product [SFinite ν] [SFinite μ] (h : Match p q B U T ν μ D E L)
    (hT : MeasurableSet T) :
    discount (D+E+L) • ((ν.map (left p q)).prod (μ.map (project p))) ≤
      ((B.law U).restrict T).map (pair p q) := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [smul_apply, smul_eq_mul, Measure.prod_apply_symm hA,
    lintegral_map (measurable_measure_prodMk_right hA) (project_measurable p),
    Measure.map_apply (pair_measurable p q) hA, Measure.restrict_apply ((pair_measurable p q) hA),
    discount_mul, discount_mul, mul_assoc, mul_assoc,
    ← lintegral_const_mul' _ _ (show discount L ≠ ∞ from ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ (show discount E ≠ ∞ from ENNReal.ofReal_ne_top)]
  apply B.pass p U (((pair_measurable p q) hA).inter hT) (project_measurable p) h.right_dom
  filter_upwards [h.cond] with z hz
  exact hz.section_le p q hT hA

end KSVacuum.Neumann
