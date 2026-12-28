import KSVacuum.GibbsTest

/-!
# The normalized law of both groups of pins under a Gibbs weight

The first group is conditioned on all values of the second. All
labels outside the two groups are integrated out before comparing.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

namespace Potential
set_option maxHeartbeats 90000

variable (f : Potential ((I × J) × Ω))
    (μ : Measure I) [IsFiniteMeasure μ] [NeZero μ]
    (ν : Measure J) [IsFiniteMeasure ν] [NeZero ν]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] [NeZero ρ]
    {A : Set ((I × J) × Ω)} (h : MeasurableSet A)

def leftEnergy (j : J) : Potential (I × Ω) :=
  f.pull (g := fun x => ((x.1,j),x.2)) (by fun_prop)

def rightEnergy : Potential (J × (I × Ω)) :=
  f.pull (g := fun z => ((z.2.1,z.1),z.2.2)) (by fun_prop)

theorem right_log (j : J) :
    (f.rightEnergy.reduce (μ.prod ρ)).F j = (((f.reduce ρ).swap).reduce μ).F j := by
  exact ((f.leftEnergy j).reduce_log ρ μ).symm

theorem reverseMeas (v : Potential (J × I)) :
    Measurable (fun z : I × J => ((v.sectionAt z.2).prob μ).logp z.1) := by
  have b := (v.cond_log_meas μ).comp (show Measurable (@Prod.swap I J) from measurable_swap)
  exact b

def pins : JointPins μ ν where
  right := (((f.reduce ρ).swap).reduce μ).prob ν
  given j := ((f.reduce ρ).swap.sectionAt j).prob μ
  measurable := reverseMeas μ (f.reduce ρ).swap
  pass := f.chance ρ A
  test := f.chance_meas ρ h
  prob := f.chance_le ρ h

theorem pins_full (z : I × J) :
    (f.pins μ ν ρ h).full z = ((f.reduce ρ).prob (μ.prod ν)).density z := by
  rw [JointPins.full,(f.reduce ρ).swap_density μ ν,
    (f.reduce ρ).swap.prob_density ν μ,mul_comm]
  rfl

theorem pins_preserving :
    MeasurePreserving Prod.fst ((f.law ((μ.prod ν).prod ρ)).restrict A)
      (f.pins μ ν ρ h).law := by
  have e : (f.pins μ ν ρ h).law = (μ.prod ν).withDensity
      (fun z => ((f.reduce ρ).prob (μ.prod ν)).density z * f.chance ρ A z) := by
    unfold JointPins.law
    congr 1
    funext z
    rw [JointPins.kept, f.pins_full]
    rfl
  rw [e]
  exact f.accepted _ _ h

end Potential
end KSVacuum.Bands
