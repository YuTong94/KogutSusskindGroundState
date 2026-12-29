import KSVacuum.MicroLocalRepeat

/-!
# Exact replication of each site energy across arbitrary multiples of the periods
-/

noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical Physical.PW.Micro MicroEuler
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r c S δ : ℝ} {U : Edge N M T → GroupQ}

open scoped unitInterval
open TreeChart Uneven.Slab.Elliptic.Exhaustion

variable {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]

omit [NeZero l] [NeZero T] in
theorem repeated_site (h : ParentTiling n m l N M T)
    {x : Input n m} (s : MicroEuler.Small r) (b : x ∈ admissibleSet n m r) (a : SpatialSite N M) :
    siteAction c (post dropField (MicroEuler.orbit r (repeatInput h x)))
      (post dropField (MicroEuler.motion r (repeatInput h x))) a =
    siteAction c (post dropField (MicroEuler.orbit r x)) (post dropField (MicroEuler.motion r x)) (downSite h a) := by
  have p (e : SpatialEdge N M) :
      coordinate e (post dropField (MicroEuler.orbit r (repeatInput h x))) =
      coordinate (downEdge h e) (post dropField (MicroEuler.orbit r x)) := by
    apply ContinuousMap.ext
    intro t
    exact congrArg projectQ (orbit_repeat h s b t e)
  have v (e : SpatialEdge N M) :
      coordinate e (post dropField (MicroEuler.motion r (repeatInput h x))) =
      coordinate (downEdge h e) (post dropField (MicroEuler.motion r x)) := by
    apply ContinuousMap.ext
    intro t
    exact congrArg projectQ (motion_repeat h s b t e)
  simp only [siteAction,squarePath,p,v,downEdge,down_plus]

omit [NeZero l] [NeZero T] in
theorem energy_lift (w : Slab r S c) (d : c ≤ r/2) (e : δ ≤ S)
    (h : ParentTiling n m l N M T) (U : Edge n m l → GroupQ) (u : Curvature U δ)
    (x : Vert N M T) :
    energyAt r c U (h.vertex x) = energyAt r c (U ∘ h.edge) x := by
  let t := ZMod.castHom h.time (ZMod l) x.2.2
  have s := w.short.toSmall
  have b := (point_box w d e u t).admissible Locality.half_level s
  have j := repeated_site (c := c) h s b (x.1,x.2.1)
  dsimp only [t] at j
  rw [← point_repeat] at j
  exact j.symm

omit [NeZero l] [NeZero T] in
theorem energy_repeat (w : Slab r S c) (d : c ≤ r/2) (e : δ ≤ S)
    (h : ParentTiling n m l N M T) (U : Edge n m l → GroupQ) (u : Curvature U δ)
    (v : Energy.Lattice) :
    energyAt r c U (project n m l v) = energyAt r c (U ∘ h.edge) (project N M T v) := by
  rw [← h.vertex_project v]
  exact energy_lift w d e h U u _

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
