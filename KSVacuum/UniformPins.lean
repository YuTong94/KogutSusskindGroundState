import KSVacuum.ChartDescent

/-!
# Zero potential and product reference measures at the coarsest scale
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

namespace Potential

def flat (I : Type) [MeasurableSpace I] : Potential I :=
  ⟨fun _ => 0,measurable_const,0,fun _ => le_rfl⟩

theorem flat_log (μ : Measure I) [IsProbabilityMeasure μ] (x : I) :
    ((flat I).prob μ).logp x = 0 := by
  simp [prob, PinLaw.normalize, Cube.logIntegral, flat]

theorem flat_law (μ : Measure I) [IsProbabilityMeasure μ] : (flat I).law μ = μ := by
  have h : ((flat I).prob μ).density = 1 := by
    ext x
    simp [PinLaw.density,flat_log]
  rw [law,h]
  exact withDensity_one

variable (μ : Measure I) [IsProbabilityMeasure μ] (ν : Measure J) [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {A B : Set ((I × J) × Ω)} (h : MeasurableSet A) (k : MeasurableSet B)
local notation "F" => flat ((I × J) × Ω)

theorem flat_preserving : MeasurePreserving Prod.fst
    (((μ.prod ν).prod ρ).restrict A) (((F).pins μ ν ρ h).law) := by
  simpa only [flat_law] using (F).pins_preserving μ ν ρ h

theorem flat_compatible
    (a : ∀ i j, (∃ y z, ((i,y),z) ∈ B) → (∃ x z, ((x,j),z) ∈ B) →
      discount L ≤ ρ ((fun z => ((i,j),z)) ⁻¹' A)) :
    ((F).pins μ ν ρ h).Compatible ((F).pins μ ν ρ k) ((F).pins μ ν ρ k) 0 0 L := by
  constructor
  · intro y z i j
    simp only [given_eq,flat,leftEnergy,reduce,swap,sectionAt,pull,Function.comp_apply,
      Cube.logIntegral,sub_self,add_zero,le_refl]
  · intro i j
    simp only [right_eq,sub_self,add_zero,le_refl]
  rintro i j ⟨y,d⟩ ⟨x,r⟩
  change discount L ≤ (F).chance ρ A (i,j)
  rw [chance_eq _ _ h]
  have q : (F).sectionAt (i,j) = flat Ω := rfl
  rw [q,flat_law]
  exact a i j ⟨y,(F).pin_witness μ ν ρ k d⟩ ⟨x,(F).pin_witness μ ν ρ k r⟩

end Potential
end KSVacuum.Bands
