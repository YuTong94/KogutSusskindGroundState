import KSVacuum.WeakQuotientExtract
import KSVacuum.WeakGaussianFlatten

/-!
# Cut the time circle into successive fine intervals
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

def flat (N S d : ℕ) : Fin S × GaugeIndex N d ≃ GaugeIndex N (S*d) :=
  (Equiv.prodAssoc (Fin S) (Fin d) _).symm.trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))

def group (N S d : ℕ) : P N (S*d) ≃ᵐ (Fin S → P N d) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (flat N S d)).symm.trans
    (MeasurableEquiv.curry (Fin S) (GaugeIndex N d) ℝ)

theorem group_apply (u : P N (S*d)) (j : Fin S) (i : Fin d) (v : Sites N) (c : Fin 3) :
    group N S d u j (i,v,c) = u (finProdFinEquiv (j,i),v,c) := rfl

theorem group_law (N S d : ℕ) : MeasurePreserving (group N S d) volume volume :=
  (Weak.Gaussian.curry_volume _ _ _).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (flat N S d)).symm
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (flat N S d)))

/-- Applying the same interval chart independently, then flattening
the retained and internal lists, has Jacobian one. -/
def bundle {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (S : ℕ) (e : X ≃ᵐ Y × Z) : (Fin S → X) ≃ᵐ (Fin S → Y) × (Fin S → Z) :=
  (MeasurableEquiv.piCongrRight (fun _ : Fin S => e)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow Y Z (Fin S))

theorem bundle_law {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    [SigmaFinite (volume : Measure Z)] (S : ℕ) {e : X ≃ᵐ Y × Z}
    (h : MeasurePreserving e volume (volume.prod volume)) :
    MeasurePreserving (bundle S e) volume (volume.prod volume) :=
  (measurePreserving_arrowProdEquivProdArrow Y Z (Fin S)
    (fun _ => volume) (fun _ => volume)).comp
      (measurePreserving_pi _ _ (fun _ : Fin S => h))

end KSVacuum.QuotientVolume.Interval
