import KSVacuum.CoverKernelReflectClock
import KSVacuum.CoverKernelReflectFuse

/-!
# Splitting all fine coordinates into sampled and auxiliary shots
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]

abbrev Sequence (N M T : ℕ) := ZMod T → Shot N M
abbrev sequenceLaw (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] :=
  periodicLaw (shotLaw N M) T

def shots (N M T : ℕ) : (Edge N M T → GroupQ) ≃ᵐ Sequence N M T :=
  (layers N M T).trans (MeasurableEquiv.arrowProdEquivProdArrow _ _ (ZMod T)).symm

theorem shots_law :
    MeasurePreserving (shots N M T) (product probability (Edge N M T)) (sequenceLaw N M T) :=
  ((measurePreserving_arrowProdEquivProdArrow (Layer N M) (Frames N M) (ZMod T)
    (fun _ => planeLaw N M) (fun _ => normalLaw N M)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)).comp layers_law

def pairTime (x : Sequence N M (T*2)) (t : ZMod T) :=
  (x (evenTime t),x (oddTime t))

theorem pairTime_law :
    MeasurePreserving (@pairTime N M T) (sequenceLaw N M (T*2))
      (periodicLaw ((shotLaw N M).prod (shotLaw N M)) T) := by
  let μ := shotLaw N M
  have a := (measurePreserving_piCongrLeft (fun _ => μ) (interlace T)).symm
    (MeasurableEquiv.piCongrLeft (fun _ => Shot N M) _)
  have b := measurePreserving_sumPiEquivProdPi
    (X := fun _ : ZMod T ⊕ ZMod T => Shot N M) (fun _ => μ)
  have e := (measurePreserving_arrowProdEquivProdArrow (Shot N M) (Shot N M) (ZMod T)
    (fun _ => μ) (fun _ => μ)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  exact e.comp (b.comp a)

def splitTrace (x : Sequence N M (T*2)) : Sequence N M T × Sequence N M T :=
  (fun t => (fuse (pairTime x t)).1,fun t => (fuse (pairTime x t)).2)

theorem splitTrace_law :
    MeasurePreserving (@splitTrace N M T) (sequenceLaw N M (T*2))
      ((sequenceLaw N M T).prod (sequenceLaw N M T)) := by
  have a := measurePreserving_pi _ _ fun _ : ZMod T => fuse_law (N := N) (M := M)
  have b := measurePreserving_arrowProdEquivProdArrow (Shot N M) (Shot N M) (ZMod T)
    (fun _ => shotLaw N M) (fun _ => shotLaw N M)
  exact b.comp (a.comp pairTime_law)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
