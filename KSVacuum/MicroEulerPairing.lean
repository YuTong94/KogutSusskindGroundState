import KSVacuum.MicroEulerClassical

/-!
# Analytic polynomial functionals on real quaternion paths
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

abbrev RealLine := C(I,ℍ)

def qScalar : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q : ℍ => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def qReverse : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }

def squareTrack (x : RealLine) := post qScalar (x * post qReverse x)

theorem squareTrack_apply (x : RealLine) (t : I) : squareTrack x t = ‖x t‖^2 := by
  rw [← real_inner_self_eq_norm_sq,Quaternion.inner_def]
  rfl

theorem squareTrack_smooth : ContDiff ℝ ω squareTrack :=
  (post qScalar).contDiff.comp (contDiff_id.mul (post qReverse).contDiff)

def total : C(I,ℝ) →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ 1).comp (integralL ℝ)

theorem total_apply (f : C(I,ℝ)) : total f = ∫ t in (0:ℝ)..1, extend f t := rfl

def coordinate (e : SpatialEdge N M) : RealPath N M →L[ℝ] RealLine :=
  post (ContinuousLinearMap.proj e)

def squarePath (x : SpatialSite N M) (p : RealPath N M) :=
  coordinate (x,.x) p * coordinate (x + spatialStep .x,.y) p -
    coordinate (x,.y) p * coordinate (x + spatialStep .y,.x) p

theorem squarePath_apply (x : SpatialSite N M) (p : RealPath N M) (t : I) :
    squareTrack (squarePath x p) t = spatialSquare (p t) x := by
  rw [squareTrack_apply]
  rfl

theorem squarePath_smooth (x : SpatialSite N M) :
    ContDiff ℝ ω (squarePath x) := by
  unfold squarePath
  apply ContDiff.sub
  · apply ContDiff.mul
    · exact (coordinate (x,.x)).contDiff
    exact (coordinate (x + spatialStep .x,.y)).contDiff
  apply ContDiff.mul
  · exact (coordinate (x,.y)).contDiff
  exact (coordinate (x + spatialStep .y,.x)).contDiff

end KSVacuum.Physical.MicroEuler
