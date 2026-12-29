import KSVacuum.CoverKernelFineInterleave
import KSVacuum.RectForestBonds
import KSVacuum.TemporalGauge

/-!
# Space-time product Haar identification without forgetting temporal links
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical
variable (N T : ℕ)

def sitePair : Config N × Gauge N ≃ᵐ (Sites N × Option Axis → GroupQ) :=
  ((MeasurableEquiv.curry (Sites N) Axis GroupQ).prodCongr
    (MeasurableEquiv.refl (Gauge N))).trans
    ((MeasurableEquiv.arrowProdEquivProdArrow (Axis → GroupQ) GroupQ (Sites N)).symm.trans
      ((MeasurableEquiv.piCongrRight (fun _ : Sites N =>
        (MeasurableEquiv.piOptionEquivProd (fun _ : Option Axis => GroupQ)).symm)).trans
          (MeasurableEquiv.curry (Sites N) (Option Axis) GroupQ).symm))

theorem sitePair_law : MeasurePreserving (sitePair N) ((law N).prod (temporal N))
    (product probability (Sites N × Option Axis)) := by
  have u : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option Axis => GroupQ)).symm
      ((product probability Axis).prod probability) (product probability (Option Axis)) :=
    ⟨MeasurableEquiv.measurable _,Measure.pi_map_piOptionEquivProd (fun _ => probability)⟩
  have a := (curry_law (Sites N) Axis probability).prod (MeasurePreserving.id (temporal N))
  have b := (measurePreserving_arrowProdEquivProdArrow (Axis → GroupQ) GroupQ (Sites N)
    (fun _ => product probability Axis) (fun _ => probability)).symm
    (MeasurableEquiv.arrowProdEquivProdArrow (Axis → GroupQ) GroupQ (Sites N))
  have d := measurePreserving_pi _ _ (fun _ : Sites N => u)
  exact (uncurry_law (Sites N) (Option Axis) probability).comp (d.comp (b.comp a))

def ringBonds : Paths (Config N × Gauge N) T ≃ᵐ Terminal N T :=
  (MeasurableEquiv.piCongrRight (fun _ : Fin T => sitePair N)).trans
    (MeasurableEquiv.curry (Fin T) (Sites N × Option Axis) GroupQ).symm

theorem ringBonds_law : MeasurePreserving (ringBonds N T) (base ((law N).prod (temporal N)) T)
    (product probability (Bond N T)) :=
  (uncurry_law (Fin T) (Sites N × Option Axis) probability).comp
    (measurePreserving_pi _ _ (fun _ : Fin T => sitePair_law N))

variable {N T}

theorem spatial_pair (p : Paths (Config N × Gauge N) T) (t : Fin T) (v : Sites N) (i : Axis) :
    ringBonds N T p (t,v,some i) = (p t).1 (v,i) := rfl

theorem temporal_pair (p : Paths (Config N × Gauge N) T) (t : Fin T) (v : Sites N) :
    ringBonds N T p (t,v,none) = (p t).2 v := rfl

end KSVacuum.Haar.Forest.Rect.Slices
