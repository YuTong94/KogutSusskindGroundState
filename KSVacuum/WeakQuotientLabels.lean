import KSVacuum.WeakQuotientStar
import KSVacuum.WeakQuotientTime

/-!
# Flattening rows and grouping the six ports per colour
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

open KSVacuum.QuotientVolume.Star

namespace Labels
variable {E H I J : Type} [Fintype E] [Fintype H] [Fintype I] [Fintype J]

abbrev Port (I : Type) := (I × Fin 3) × Fin 6
abbrev Layout (H I J : Type) := H ⊕ Port I ⊕ J

def rows (e : H ⊕ J ≃ E) :
    (E → ℝ) ≃ᵐ (H → ℝ) × (J → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

theorem rows_law (e : H ⊕ J ≃ E) :
    MeasurePreserving (rows e) volume (volume.prod volume) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).symm
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e))

def ports (e : Port I ≃ E) : (E → ℝ) ≃ᵐ Batch I :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm.trans
    (MeasurableEquiv.curry (I × Fin 3) (Fin 6) ℝ)

theorem ports_law (e : Port I ≃ E) :
    MeasurePreserving (ports e) volume volume :=
  (Weak.Gaussian.curry_volume _ _ _).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).symm
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e))

def label (e : Layout H I J ≃ E) :
    (E → ℝ) ≃ᵐ (H → ℝ) × Batch I × (J → ℝ) :=
  (rows e).trans ((MeasurableEquiv.refl _).prodCongr
    ((rows (.refl _)).trans ((ports (.refl _)).prodCongr (.refl _))))

theorem label_law (e : Layout H I J ≃ E) :
    MeasurePreserving (label e) volume (volume.prod (volume.prod volume)) :=
  ((MeasurePreserving.id volume).prod
    (((ports_law (.refl _)).prod (MeasurePreserving.id volume)).comp
      (rows_law (.refl _)))).comp (rows_law e)

omit [Fintype E] [Fintype H] [Fintype I] [Fintype J]

theorem label_apply (e : Layout H I J ≃ E) (x : E → ℝ) :
    label e x =
      (fun h => x (e (.inl h)),fun i j => x (e (.inr (.inl (i,j)))),
       fun k => x (e (.inr (.inr k)))) := rfl

theorem label_add (e : Layout H I J ≃ E) (x y : E → ℝ) :
    label e (x+y) = label e x + label e y := rfl

end Labels

end KSVacuum.QuotientVolume
