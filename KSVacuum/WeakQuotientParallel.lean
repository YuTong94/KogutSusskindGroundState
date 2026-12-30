import KSVacuum.WeakQuotientSigned

/-!
# Independent orthogonal changes of frame on all six ports
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

namespace Star
variable {I : Type} [Fintype I]

abbrev FrameIndex (I : Type) := I × Fin 6

def move (I : Type) : FrameIndex I × Fin 3 ≃ Labels.Port I where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def colours (I : Type) [Fintype I] : Batch I ≃ᵐ (FrameIndex I → Circle.Color) :=
  ((MeasurableEquiv.curry (I × Fin 3) (Fin 6) ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (move I)).symm).trans
      (MeasurableEquiv.curry (FrameIndex I) (Fin 3) ℝ)

theorem colours_law (I : Type) [Fintype I] :
    MeasurePreserving (colours I) volume volume :=
  (Weak.Gaussian.curry_volume _ _ _).comp
    (((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (move I)).symm
      (MeasurableEquiv.piCongrLeft _ _)).comp
      ((Weak.Gaussian.curry_volume _ _ ℝ).symm (MeasurableEquiv.curry _ _ _)))

variable (g : FrameIndex I → Haar.GroupQ) (b : FrameIndex I → Bool)
def parallel : Frames I where
  change := (colours I).trans ((MeasurableEquiv.piCongrRight
    (fun i => signedMap (g i) (b i))).trans (colours I).symm)
  add x y := by
    funext p j
    exact congrFun (map_add (signed (g (p.1,j)) (b (p.1,j)))
      (fun i => x (p.1,i) j) (fun i => y (p.1,i) j)) p.2
  law := ((colours_law I).symm (colours I)).comp
    ((measurePreserving_pi _ _ (fun i => signed_law (g i) (b i))).comp (colours_law I))

theorem parallel_apply (x : Batch I) (i : I) (c : Fin 3) (j : Fin 6) :
    (parallel g b).change x (i,c) j =
      signed (g (i,j)) (b (i,j)) (fun a => x (i,a) j) c := rfl

end Star

end KSVacuum.QuotientVolume
