import KSVacuum.CoarseSplit

/-!
# The coarsest reference laws on a finite grid

Both laws are restrictions of the same product of independent
normalized quaternion Haar measures.
-/

noncomputable section
open MeasureTheory Set
open scoped Quaternion
namespace KSVacuum.Bands.Geometry
open Haar

variable {κ ι V : Type} {r s t d e D : ℝ}

theorem Face.continuous (f : Face ι) : Continuous f.error := by
  have m : Continuous reprQ := continuous_subtypeVal
  unfold error
  exact ((m.comp ((continuous_apply f.a).mul (continuous_apply f.b))).sub
    (m.comp ((continuous_apply f.c).mul (continuous_apply f.d)))).norm

namespace Grid
variable [Fintype ι] [Fintype κ]

theorem test (G : Grid V ι) (d : ℝ) : MeasurableSet {U | G.regular U d} := by
  apply IsClosed.measurableSet
  simp only [regular,Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le f.continuous continuous_const

variable (G : Grid V (Slots κ ι))

def stage (d t : ℝ) : Stage (Slots κ ι → GroupQ) (κ → GroupQ) where
  target := (product probability _).restrict {U | G.regular U t}
  source := (product probability _).restrict {U | G.regular U d}
  left U := U ∘ aSlot
  right U := U ∘ bSlot
  ml := Measurable.of_eval fun _ => measurable_pi_apply _
  mr := Measurable.of_eval fun _ => measurable_pi_apply _
  regular := {U | G.regular U t}
  strict := {U | G.regular U d}
  mreg := G.test t
  support := ae_restrict_mem (G.test t)
  support' := ae_restrict_mem (G.test d)

def accepted (d : ℝ) := assemble ⁻¹' {U | G.regular U d}

theorem accepted_meas (d : ℝ) : MeasurableSet (G.accepted d) :=
  (assemble_law κ ι).measurable (G.test d)

theorem accepted_projection (d t c : ℝ) :
    MeasurePreserving Prod.fst ((chartLaw κ ι).restrict (G.accepted c))
      (((product probability _).restrict {U | G.regular U c}).map (G.stage d t).band) :=
  projection (assemble_law κ ι) (G.test c) (fun _ => rfl)

end Grid
end KSVacuum.Bands.Geometry
