import KSVacuum.MicroLocalIteration

/-!
# Repetition of the analytic stationary orbit, velocity and rescaled input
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
open Locality
variable {x : Input n m}

omit [NeZero T] [NeZero l] in
theorem motion_repeat_path (s : Small r) (d : x ∈ admissibleSet n m r) :
    MicroEuler.motion r (repeatInput h x) = repeatPath h (MicroEuler.motion r x) := by
  have w : ‖repeatPath h (MicroEuler.motion r x)‖ ≤ r := by
    apply path_bound s.pos.le
    intro e
    rw [split_repeat]
    exact (unpack_norm (MicroEuler.motion r x) (downEdge h e)).trans (motion_bound s d).le
  have e : iteration x (MicroEuler.motion r x) = MicroEuler.motion r x := (iteration_inside s d).spec.2
  exact (iteration_inside s (repeat_admissible h d)).unique w
    ((repeat_iteration h x _).trans (congrArg (repeatPath h) e))

omit [NeZero T] [NeZero l] in
theorem motion_repeat (s : Small r) (d : x ∈ admissibleSet n m r) (t : I)
    (e : SpatialEdge N M) :
    MicroEuler.motion r (repeatInput h x) t e = MicroEuler.motion r x t (downEdge h e) := by
  rw [motion_repeat_path h s d,repeatPath,pack_apply,MicroEuler.split,unpack_apply]

omit [NeZero T] [NeZero l] in
theorem orbit_repeat (s : Small r) (d : x ∈ admissibleSet n m r) (t : I)
    (e : SpatialEdge N M) :
    orbit r (repeatInput h x) t e = orbit r x t (downEdge h e) := by
  have w : MicroEuler.split (orbit r (repeatInput h x)) e = MicroEuler.split (orbit r x) (downEdge h e) := by
    change MicroEuler.split (position (x.1 ∘ downEdge h) (MicroEuler.motion r (repeatInput h x))) e =
      MicroEuler.split (position x.1 (MicroEuler.motion r x)) (downEdge h e)
    rw [motion_repeat_path h s d,repeat_position]
  exact congrArg (fun u : Line => u t) w

omit [NeZero T] [NeZero l] in
theorem track_repeat (s : Small r) (d : x ∈ admissibleSet n m r) (t : I) :
    track r (repeatInput h x) t = repeatInput h (track r x t) := by
  rw [track_apply,track_apply]
  exact Prod.ext rfl (Prod.ext (funext (orbit_repeat h s d t)) rfl)

omit [NeZero T] [NeZero l] in
theorem speed_repeat (s : Small r) (d : x ∈ admissibleSet n m r) (t : I) :
    trackSpeed r (repeatInput h x) t = repeatInput h (trackSpeed r x t) := by
  rw [trackSpeed_apply,trackSpeed_apply]
  exact Prod.ext rfl (Prod.ext (funext (motion_repeat h s d t)) rfl)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
