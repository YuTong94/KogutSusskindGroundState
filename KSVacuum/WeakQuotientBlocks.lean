import KSVacuum.WeakQuotientStar
import KSVacuum.WeakQuotientRegroup

/-!
# Forest coordinates followed by star elimination
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

open KSVacuum.QuotientVolume.Star

namespace Block

variable {I J F X Y Z : Type} [Fintype I] [Fintype J]
    [MeasureSpace F] [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]

/-- A determinant-one forest separation and two relabellings, before and
after applying the six-link star system and the linear reference. -/
structure Data (I J F X Y Z : Type) [Fintype I] [Fintype J]
    [MeasureSpace F] [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z] where
  forest : X ≃ᵐ F × Batch I × (J → ℝ)
  forest_law : MeasurePreserving forest volume (volume.prod (volume.prod volume))
  coarse : Batch I ≃ᵐ Y
  coarse_law : MeasurePreserving coarse volume volume
  free : (J → ℝ) ≃ᵐ Z
  free_law : MeasurePreserving free volume volume
  lower : (J → ℝ) → Batch I
  reference : Batch I → (J → ℝ)
  lower_meas : Measurable lower
  reference_meas : Measurable reference

variable (b : Data I J F X Y Z) (n : ℕ) (hn : 0 < n)

def Data.block : X ≃ᵐ F × Y × Z :=
  b.forest.trans ((MeasurableEquiv.refl F).prodCongr
    ((eliminate n hn b.lower_meas b.reference_meas).trans (b.coarse.prodCongr b.free)))

theorem Data.block_apply (x : X) :
    b.block n hn x =
      let u := b.forest x
      let y := batch I (n:ℝ)⁻¹ u.2.1 + b.lower u.2.2
      (u.1,b.coarse y,b.free (u.2.2 - b.reference y)) := rfl

theorem Data.block_law [SFinite (volume : Measure F)] [SFinite (volume : Measure Y)] [SFinite (volume : Measure Z)] :
    MeasurePreserving (b.block n hn) volume
      (ENNReal.ofReal ((n:ℝ)^(24 * Fintype.card I)) •
       volume.prod (volume.prod volume)) := by
  have e := ((b.coarse_law.prod b.free_law).smul_measure _).comp
    (eliminate_law n hn b.lower_meas b.reference_meas)
  have d := ((MeasurePreserving.id (volume : Measure F)).prod e).comp b.forest_law
  rw [Measure.prod_smul_right] at d
  exact d

end Block

end KSVacuum.QuotientVolume
