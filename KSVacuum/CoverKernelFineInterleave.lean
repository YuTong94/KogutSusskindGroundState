import KSVacuum.CoverKernelFineInterval

/-!
# Haar identification of a microscopic ring with all spatial and temporal planes
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing
variable (Ω G : Type) [MeasurableSpace Ω] [MeasurableSpace G] (l k : ℕ)

def pack : Paths (Ω × G) (l*(k+1)) ≃ᵐ Paths Ω l × Paths (Micro Ω G k) l :=
  (MeasurableEquiv.piCongrLeft (fun _ => Ω × G)
    (finProdFinEquiv : Fin l × Fin (k+1) ≃ Fin (l*(k+1)))).symm.trans
    ((MeasurableEquiv.curry (Fin l) (Fin (k+1)) (Ω × G)).trans
      ((MeasurableEquiv.piCongrRight (fun _ : Fin l => interval Ω G k)).trans
        (MeasurableEquiv.arrowProdEquivProdArrow Ω (Micro Ω G k) (Fin l))))

variable {Ω G l k}

theorem unpack_plane (z : Paths Ω l × Paths (Micro Ω G k) l) (i : Fin l) :
    ((pack Ω G l k).symm z (finProdFinEquiv (i,0))).1 = z.1 i :=
  congrArg (fun p => p.1 i) ((pack Ω G l k).apply_symm_apply z)

theorem pack_law (μ : Measure Ω) (ν : Measure G)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (l k : ℕ) :
    MeasurePreserving (pack Ω G l k) (base (μ.prod ν) (l*(k+1)))
      ((base μ l).prod (base (microLaw μ ν k) l)) := by
  let e := (finProdFinEquiv : Fin l × Fin (k+1) ≃ Fin (l*(k+1)))
  have a := (measurePreserving_piCongrLeft (fun _ => μ.prod ν) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ => Ω × G) e)
  have b := (curry_law (Fin l) (Fin (k+1)) (μ.prod ν)).comp a
  have c := (measurePreserving_pi _ _ (fun _ : Fin l => interval_law μ ν k)).comp b
  exact (measurePreserving_arrowProdEquivProdArrow Ω (Micro Ω G k) (Fin l) (fun _ => μ)
    (fun _ => microLaw μ ν k)).comp c

end KSVacuum.Haar.Forest.Rect.Slices
