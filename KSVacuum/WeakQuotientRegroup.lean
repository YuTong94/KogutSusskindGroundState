import KSVacuum.WeakQuotientTriangular

/-!
# Regrouping the full blocked coordinates for cancellation
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

variable {H P Z Y : Type} [MeasureSpace H] [MeasureSpace P] [MeasureSpace Z]
    [MeasureSpace Y]

def regroup (H P Y Z : Type) [MeasureSpace H] [MeasureSpace P] [MeasureSpace Y]
    [MeasureSpace Z] : H × (P × Y) × Z ≃ᵐ (H × P) × (Y × Z) :=
  ((MeasurableEquiv.refl H).prodCongr MeasurableEquiv.prodAssoc).trans
    MeasurableEquiv.prodAssoc.symm

theorem regroup_law [SFinite (volume : Measure H)] [SFinite (volume : Measure P)]
    [SFinite (volume : Measure Y)] [SFinite (volume : Measure Z)] :
    MeasurePreserving (regroup H P Y Z) (volume.prod ((volume.prod volume).prod volume))
      ((volume.prod volume).prod (volume.prod volume)) :=
  ((measurePreserving_prodAssoc volume volume (volume.prod volume)).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id volume).prod
      (measurePreserving_prodAssoc volume volume volume))

end KSVacuum.QuotientVolume
