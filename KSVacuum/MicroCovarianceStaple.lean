import KSVacuum.MicroCovarianceAction

/-!
# Covariance of incident plaquettes and the projected acceleration
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace FrameShift

variable (R : FrameShift N M)

omit [NeZero N] [NeZero M]

theorem upper (A : RealField N M) (x : SpatialSite N M) (i : Axis) :
    upperQ (R.transform A) x i = R.link (x,i) (upperQ A (x+R.shift) i) := by
  simp only [upperQ,transform_apply,link,edge_apply,rotate_star,
    add_right_comm x (spatialStep i.other) (spatialStep i),
    add_right_comm x (spatialStep i.other) R.shift,add_right_comm x (spatialStep i) R.shift,
    rotate_mul]

theorem lower (A : RealField N M) (x : SpatialSite N M) (i : Axis) :
    lowerQ (R.transform A) x i =
      R.link (x + spatialStep i.other,i) (lowerQ A (x+R.shift) i) := by
  simp only [lowerQ,transform_apply,link,edge_apply,rotate_star,
    add_right_comm x (spatialStep i.other) (spatialStep i),
    add_right_comm x (spatialStep i) R.shift,rotate_mul]

theorem incident_transform (m : ℝ) (A : RealField N M) (e : SpatialEdge N M) :
    incident (uniform N M m) (R.transform A) e =
      R.link e (incident (uniform N M m) A (R.edge e)) := by
  obtain ⟨x,i⟩ := e
  have h : x - spatialStep i.other + R.shift = x + R.shift - spatialStep i.other := by abel
  simp only [incident,uniform,R.upper,R.lower,sub_add_cancel,h,edge_apply,map_add,map_smul]

theorem ambient_transform (m : ℝ) (A W : RealField N M) (e : SpatialEdge N M) :
    ambient (uniform N M m) (R.transform A) (R.transform W) e =
      R.link e (ambient (uniform N M m) A W (R.edge e)) := by
  simp only [ambient,radial,incident_transform,transform_apply,map_sub,map_smul,link,rotate_inner]

end FrameShift

end KSVacuum.Physical.MicroEuler
