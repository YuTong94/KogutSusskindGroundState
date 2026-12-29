import KSVacuum.MicroCovariancePath

/-!
# Covariance of the two outgoing kinetic integrals and the based magnetic integral
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace FrameShift

variable (R : FrameShift N M)
variable {r s : ℝ} {X Y : State N M}

omit [NeZero N] [NeZero M] in
theorem plaquette (A : RealField N M) (x : SpatialSite N M) :
    spatialSquare (R.transform A) x = spatialSquare A (x+R.shift) := by
  simp only [spatialSquare,transform_apply,link,edge_apply,rotate_mul,
    add_right_comm x (spatialStep .x) (spatialStep .y),
    add_right_comm x (spatialStep .x) R.shift,add_right_comm x (spatialStep .y) R.shift,
    ← map_sub,rotate_norm]

theorem kinetic (W : RealPath N M) (e : SpatialEdge N M) :
    squareTrack (coordinate e (post R.transform W)) =
      squareTrack (coordinate (R.edge e) W) := by
  apply ContinuousMap.ext
  intro t
  rw [squareTrack_apply,squareTrack_apply]
  change ‖R.transform (W t) e‖^2 = ‖W t (R.edge e)‖^2
  rw [transform_apply,link,rotate_norm]

theorem magnetic (P : RealPath N M) (x : SpatialSite N M) :
    squareTrack (squarePath x (post R.transform P)) =
      squareTrack (squarePath (x+R.shift) P) := by
  apply ContinuousMap.ext
  intro t
  rw [squarePath_apply,squarePath_apply,post_apply,plaquette]

theorem site (c : ℝ) (P W : RealPath N M) (x : SpatialSite N M) :
    siteAction c (post R.transform P) (post R.transform W) x = siteAction c P W (x+R.shift) := by
  simp only [siteAction,R.kinetic,R.magnetic,edge_apply]

theorem root (h : Tube r s X Y) (x : SpatialSite N M) :
    rootEnergy r s (R.act X) (R.act Y) x = rootEnergy r s X Y (x+R.shift) := by
  rw [rootEnergy,rootPrincipal,(R.branch h).1,(R.branch h).2,R.site]
  rfl

end FrameShift

end KSVacuum.Physical.MicroEuler
