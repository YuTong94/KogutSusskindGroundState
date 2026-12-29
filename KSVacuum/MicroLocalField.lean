import KSVacuum.MicroLocalData
import KSVacuum.RectLocalTransport

/-!
# Spatial dependence of both observed slices in temporal gauge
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
variable {a b : SpatialSite N M} {n R : ℕ}

omit [NeZero N] [NeZero M] [NeZero T] in
theorem offset_near (a : SpatialSite N M) (t : ZMod T) (i : Option Axis) :
    Rect.Near 1 (point a t) (point (a + Locality.shift N M i) t) := by
  cases i with
  | none => simp only [Locality.shift,Option.elim_none,add_zero]; exact .refl _
  | some i =>
    change Rect.Near 1 (point a t) (point (a + spatialStep i) t)
    rw [point_space]
    exact near_add _

omit [NeZero N] [NeZero M] [NeZero T] in
theorem site_near (h : Locality.NearSite a n b) (t : ZMod T) :
    Rect.Near (2*n) (point a t) (point b t) := by
  induction n generalizing b with
  | zero =>
    change a = b at h
    subst b
    exact .refl _
  | succ n ih =>
    obtain ⟨i,j,u⟩ := h
    have v := offset_near (b-Locality.shift N M i) t i
    rw [sub_add_cancel] at v
    exact ((ih u).trans (offset_near _ t j).symm).join v (by omega)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem point_agree {a : ℕ} {x : Vert N M T} (q : Rect.Agree x R U V) (b : 2*a+1 ≤ R)
    (c : ℝ) : Locality.Agree (x.1,x.2.1) a (pointData U x.2.2 c) (pointData V x.2.2 c) := by
  have p (e : SpatialEdge N M) (he : Locality.NearSite (x.1,x.2.1) a e.1) :
      Rect.Near (2*a) x (point e.1 x.2.2) := site_near he x.2.2
  refine ⟨?_,?_,fun _ _ => rfl⟩
  · intro e he
    change includeQ (reprQ (plane U x.2.2 e)) = includeQ (reprQ (plane V x.2.2 e))
    rw [plane,plane,q (point e.1 x.2.2,axis e.2) ((p e he).mono (by omega))]
  intro e he
  change includeQ (reprQ (back U x.2.2 e)) = includeQ (reprQ (back V x.2.2 e))
  rw [back,back,point_time,q (point e.1 x.2.2,2) ((p e he).mono (by omega)),
    q (point e.1 x.2.2 + step 2,axis e.2) ((p e he).join (near_add 2) b),q (point e.1 x.2.2 + step (axis e.2),2) ((p e he).join (near_add _) b)]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
