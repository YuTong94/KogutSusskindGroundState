import KSVacuum.MicroLocalData
import KSVacuum.VarianceSymmetryTiling

/-!
# Periodic lifts of the spatial data through a tiling of spacetime
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l] (h : ParentTiling n m l N M T)

def downSite (a : SpatialSite N M) : SpatialSite n m :=
  (ZMod.castHom h.east (ZMod n) a.1,ZMod.castHom h.north (ZMod m) a.2)

def downEdge (e : SpatialEdge N M) : SpatialEdge n m := (downSite h e.1,e.2)

def repeatInput (x : Input n m) : Input N M :=
  (x.1 ∘ downEdge h,x.2.1 ∘ downEdge h,x.2.2 ∘ downSite h)

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem down_plus (a : SpatialSite N M) (i : Axis) :
    downSite h (a + spatialStep i) = downSite h a + spatialStep i := by
  cases i <;> simp [downSite,spatialStep,-ZMod.castHom_apply]

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem down_minus (a : SpatialSite N M) (i : Axis) :
    downSite h (a - spatialStep i) = downSite h a - spatialStep i := by
  cases i <;> simp [downSite,spatialStep,-ZMod.castHom_apply]

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem down_point (a : SpatialSite N M) (t : ZMod T) :
    h.vertex (point a t) = point (downSite h a) (ZMod.castHom h.time (ZMod l) t) := rfl

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem point_repeat (U : Edge n m l → GroupQ) (t : ZMod T) (c : ℝ) :
    pointData (U ∘ h.edge) t c =
      repeatInput h (pointData U (ZMod.castHom h.time (ZMod l) t) c) := by
  have b : back (U ∘ h.edge) t = back U (ZMod.castHom h.time (ZMod l) t) ∘ downEdge h := by
    funext e
    simp only [back,Function.comp_apply,← point_space,ParentTiling.edge,down_point,map_add,
      map_one,downEdge,down_plus]
  rw [pointData,b]
  rfl

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
