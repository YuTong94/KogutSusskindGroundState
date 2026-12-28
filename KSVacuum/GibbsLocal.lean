import KSVacuum.PinOscillation

/-!
# Comparing Gibbs marginals for the two pin groups
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

namespace Potential

variable (f : Potential ((I × J) × Ω))
    (μ : Measure I) [IsFiniteMeasure μ] [NeZero μ]
    (ν : Measure J) [IsFiniteMeasure ν] [NeZero ν]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] [NeZero ρ]
    {A : Set ((I × J) × Ω)} (h : MeasurableSet A)

variable (g k : Potential ((I × J) × Ω))
    {B C : Set ((I × J) × Ω)} (b : MeasurableSet B) (c : MeasurableSet C)

theorem given_eq (j : J) (i : I) : ((f.pins μ ν ρ h).given j).logp i =
    ((f.leftEnergy j).reduce ρ).F i - Cube.logIntegral μ ((f.reduce ρ).swap.sectionAt j).F :=
  rfl

theorem right_eq (j : J) : (f.pins μ ν ρ h).right.logp j =
    (f.rightEnergy.reduce (μ.prod ρ)).F j -
      Cube.logIntegral ν ((f.reduce ρ).swap.reduce μ).F := by
  rw [f.right_log]
  rfl

theorem pin_witness {z : I × J} (e : (f.pins μ ν ρ h).pass z ≠ 0) :
    ∃ u, (z,u) ∈ A := by
  change f.chance ρ A z ≠ 0 at e
  rw [f.chance_eq ρ h] at e
  by_contra! r
  have a : (fun y => (z,y)) ⁻¹' A = ∅ := eq_empty_iff_forall_notMem.mpr r
  exact e (by rw [a,measure_empty])

theorem compatible
    (u : ∀ j v, (f.leftEnergy j).Local (g.leftEnergy v) ρ D)
    (v : f.rightEnergy.Local k.rightEnergy (μ.prod ρ) E)
    (a : ∀ i j, (∃ y z, ((i,y),z) ∈ B) → (∃ x z, ((x,j),z) ∈ C) →
      discount L ≤ ((f.sectionAt (i,j)).law ρ) ((fun z => ((i,j),z)) ⁻¹' A)) :
    (f.pins μ ν ρ h).Compatible (g.pins μ ν ρ b) (k.pins μ ν ρ c) D E L := by
  refine ⟨fun j y => (u j y).near (f.given_eq μ ν ρ h j) (g.given_eq μ ν ρ b y),
    v.near (f.right_eq μ ν ρ h) (k.right_eq μ ν ρ c),?_⟩
  rintro i j ⟨y,d⟩ ⟨x,r⟩
  change discount L ≤ f.chance ρ A (i,j)
  rw [f.chance_eq ρ h]
  exact a i j ⟨y,g.pin_witness μ ν ρ b d⟩ ⟨x,k.pin_witness μ ν ρ c r⟩

end Potential
end KSVacuum.Bands
