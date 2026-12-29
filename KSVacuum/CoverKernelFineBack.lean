import KSVacuum.CoverKernelFineDensity
import KSVacuum.MicroHeatSquare
import KSVacuum.RegularUpperSlice

/-!
# The temporal gauge action gives exactly the transported second plane
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Physical.PW.Micro Mesh.MicroSlice Fin.CommRing
open scoped ENNReal
variable {N T : ℕ} [NeZero N] [NeZero T]
  (p : Paths (Config N × Gauge N) T) (t : Fin T)

abbrev bondsOf (p : Paths (Config N × Gauge N) T) :=
  latticeBonds N T (ringBonds N T p)

theorem front_plane :
    plane (bondsOf p) (ZMod.finEquiv T t) = squareSpatial (p t).1 := by
  funext e
  change ringBonds N T p ((ZMod.finEquiv T).symm (ZMod.finEquiv T t),
    spatialSiteEquiv N e.1,directions (directions.symm (some e.2))) = _
  rw [RingEquiv.symm_apply_apply,directions.apply_symm_apply]
  exact spatial_pair p t _ _

theorem time_link (x : SpatialSite N N) :
    bondsOf p (Mesh.MicroSlice.point x (ZMod.finEquiv T t),2) =
      (p t).2 (spatialSiteEquiv N x) := by
  change ringBonds N T p ((ZMod.finEquiv T).symm (ZMod.finEquiv T t),
    spatialSiteEquiv N x,none) = _
  rw [RingEquiv.symm_apply_apply]
  exact temporal_pair p t _

theorem back_plane (hn : 0 < N) :
    back (bondsOf p) (ZMod.finEquiv T t) =
      squareSpatial (transform hn (p t).2 (p (finRotate T t)).1) := by
  funext e
  rw [back,← point_space,time_link,time_link,spatial_target hn]
  have y : ZMod.finEquiv T t + 1 = ZMod.finEquiv T (finRotate T t) := by
    rw [finRotate_apply,map_add,map_one]
  rw [y]
  exact congrArg (fun u => (p t).2 (spatialSiteEquiv N e.1) * u *
    ((p t).2 (Haar.target hn (spatialSiteEquiv N e.1,e.2)))⁻¹)
      (congrFun (front_plane p (finRotate T t)) e)

end KSVacuum.Haar.Forest.Rect.Slices
