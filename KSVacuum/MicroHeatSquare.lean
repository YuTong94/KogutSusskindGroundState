import KSVacuum.MicroHeatPotential
import KSVacuum.Configurations
import KSVacuum.HaarTree

/-!
# Square-lattice spatial edges in finite and cyclic coordinates
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Fin.CommRing

def spatialSiteEquiv (N : ℕ) [NeZero N] : SpatialSite N N ≃ Sites N :=
  Equiv.prodCongr (ZMod.finEquiv N).symm.toEquiv (ZMod.finEquiv N).symm.toEquiv

def spatialEdgeEquiv (N : ℕ) [NeZero N] : SpatialEdge N N ≃ Haar.Edge N :=
  Equiv.prodCongr (spatialSiteEquiv N) (Equiv.refl Axis)

variable {N : ℕ} [NeZero N]

def squareSpatial (U : Config N) : SpatialEdge N N → GroupQ := U ∘ spatialEdgeEquiv N

theorem squareSpatial_law :
    MeasurePreserving (@squareSpatial N _) (law N) (Haar.product probability (SpatialEdge N N)) :=
  (measurePreserving_piCongrLeft (fun _ => probability) (spatialEdgeEquiv N)).symm
    (MeasurableEquiv.piCongrLeft (fun _ => GroupQ) (spatialEdgeEquiv N))

theorem spatial_cast (hn : 0 < N) (v : Site) :
    spatialSiteEquiv N (v.1,v.2) = lattice hn v := by
  have c (x : ℤ) : (ZMod.finEquiv N).symm (x : ZMod N) = residue hn x := by
    rw [map_intCast,Fin.ext_iff,Fin.val_intCast]
    rfl
  exact Prod.ext (c _) (c _)

theorem spatial_target (hn : 0 < N) (x : SpatialSite N N) (i : Axis) :
    spatialSiteEquiv N (x + spatialStep i) = Haar.target hn (spatialSiteEquiv N x,i) := by
  let v := liftSite (spatialSiteEquiv N x)
  have b : ((v.1:ZMod N),(v.2:ZMod N)) = x :=
    (spatialSiteEquiv N).injective ((spatial_cast hn v).trans (lattice_at hn _))
  change _ = lattice hn (move v i 1)
  rw [← spatial_cast hn]
  apply congrArg (spatialSiteEquiv N)
  rw [← b]
  cases i <;> simp [move,spatialStep]

end KSVacuum.Physical.PW.Micro
