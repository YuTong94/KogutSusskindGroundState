import KSVacuum.CoverKernelFineTranspose
import KSVacuum.MicroPath

/-!
# Grouping one interval into a retained plane and its interior
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing
variable (Ω G : Type) [MeasurableSpace Ω] [MeasurableSpace G] (k : ℕ)

/-- At the start of an interval retain the spatial plane. The last
temporal link closes the interval at the next retained plane. -/
def interval : Paths (Ω × G) (k+1) ≃ᵐ Ω × Micro Ω G k :=
  let spatial := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Ω) 0
  let temporal := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => G)
    (Fin.last k)).trans MeasurableEquiv.prodComm
  let combine : Paths Ω k × Paths G k × G ≃ᵐ Micro Ω G k :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.arrowProdEquivProdArrow Ω G (Fin k)).symm.prodCongr
        (MeasurableEquiv.refl G))
  (MeasurableEquiv.arrowProdEquivProdArrow Ω G (Fin (k+1))).trans
    ((spatial.prodCongr temporal).trans
      (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl Ω).prodCongr combine)))

variable {Ω G k}

theorem interval_start (p : Paths (Ω × G) (k+1)) :
    (interval Ω G k p).1 = (p 0).1 := rfl

theorem interval_inner (p : Paths (Ω × G) (k+1)) (i : Fin k) :
    (interval Ω G k p).2.1 i = ((p i.succ).1,(p i.castSucc).2) := by
  change ((p i.succ).1,(p ((Fin.last k).succAbove i)).2) = _
  rw [Fin.succAbove_last]

theorem interval_last (p : Paths (Ω × G) (k+1)) :
    (interval Ω G k p).2.2 = (p (Fin.last k)).2 := rfl

theorem interval_law (μ : Measure Ω) (ν : Measure G)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    MeasurePreserving (interval Ω G k) (base (μ.prod ν) (k+1))
      (μ.prod (microLaw μ ν k)) := by
  have a := measurePreserving_arrowProdEquivProdArrow Ω G (Fin (k+1)) (fun _ => μ) (fun _ => ν)
  have b := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0
  have c := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) (Fin.last k)
  have d := (b.prod (Measure.measurePreserving_swap.comp c)).comp a
  have e := (measurePreserving_prodAssoc μ (base μ k) ((base ν k).prod ν)).comp d
  have f := (measurePreserving_prodAssoc (base μ k) (base ν k) ν).symm MeasurableEquiv.prodAssoc
  have g := (measurePreserving_arrowProdEquivProdArrow Ω G (Fin k) (fun _ => μ)
    (fun _ => ν)).symm (MeasurableEquiv.arrowProdEquivProdArrow Ω G (Fin k))
  exact ((MeasurePreserving.id μ).prod ((g.prod (MeasurePreserving.id ν)).comp f)).comp e

end KSVacuum.Haar.Forest.Rect.Slices
