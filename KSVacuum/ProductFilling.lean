import KSVacuum.UniformPins

/-!
# A positive mass of completions gives coarsest-stage domination

It suffices to find a completion separately for each pair of bands
that occurs. There is no measurable selection of completions here.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

open scoped Potential
variable {U B : Type} [MeasurableSpace U] [MeasurableSpace B]
    {Y : Stage U B} {τ σ σ' : Measure U} {l : ℝ}

open Potential

theorem base_domination (m : Measure B) [IsProbabilityMeasure m]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] {A H : Set ((B × B) × Ω)}
    (ma : MeasurableSet A) (mh : MeasurableSet H)
    (src : MeasurePreserving Prod.fst (((m.prod m).prod ρ).restrict H)
      (Y.source.map Y.band))
    (dst : MeasurePreserving Prod.fst (((m.prod m).prod ρ).restrict A)
      (Y.target.map Y.band))
    (a : ∀ i j, (∃ y z, ((i,y),z) ∈ H) → (∃ x z, ((x,j),z) ∈ H) →
      discount D ≤ ρ ((fun z => ((i,j),z)) ⁻¹' A)) :
    Y.Dominates (discount D) := by
  have h := (flat_compatible m m ρ ma mh a).domination
  rw [zero_add,zero_add,← (flat_preserving m m ρ mh).map_eq,src.map_eq,
    ← (flat_preserving m m ρ ma).map_eq,dst.map_eq,Measure.map_map measurable_fst Y.mb,
    Measure.map_map measurable_snd Y.mb] at h
  rw [Stage.Dominates,Stage.pair,← Measure.map_prod_map _ _ Y.ml Y.mr]
  exact h

theorem projection {m : Measure (B × B)} {ρ : Measure Ω} {G : Set U}
    {f : ((B × B) × Ω) → U} {τ : Measure U}
    (p : MeasurePreserving f (m.prod ρ) τ) (h : MeasurableSet G)
    (b : ∀ z, Y.band (f z) = z.1) :
    MeasurePreserving Prod.fst ((m.prod ρ).restrict (f ⁻¹' G)) ((τ.restrict G).map Y.band) := by
  refine ⟨measurable_fst,?_⟩
  rw [← p.map_eq,Measure.restrict_map p.measurable h,Measure.map_map Y.mb p.measurable]
  exact Measure.map_congr (ae_of_all _ fun z => (b z).symm)

end KSVacuum.Bands
