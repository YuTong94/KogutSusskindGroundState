import KSVacuum.MicroLocalLift
import KSVacuum.MicroLocalSplit

/-!
# Exact compatibility of the local Euler iteration with periodic repetition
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

omit [NeZero T] [NeZero l] in
theorem repeat_box {x : Input n m} {k : ℝ} (d : Box r k x) : Box r k (repeatInput h x) := by
  constructor
  · exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans d.left)).mpr fun e =>
      (norm_le_pi_norm x.1 (downEdge h e)).trans d.left
  · exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans d.gap)).mpr fun e =>
      (norm_le_pi_norm (x.2.1-x.1) (downEdge h e)).trans d.gap
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans d.face)).mpr fun a =>
    (norm_le_pi_norm x.2.2 (downSite h a)).trans d.face

omit [NeZero T] [NeZero l] in
theorem repeat_admissible {x : Input n m} (d : x ∈ admissibleSet n m r) :
    repeatInput h x ∈ admissibleSet N M r := by
  refine ⟨lt_of_le_of_lt ?_ d.1,lt_of_le_of_lt ?_ d.2.1,lt_of_le_of_lt ?_ d.2.2⟩
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e =>
      norm_le_pi_norm x.1 (downEdge h e)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e =>
      norm_le_pi_norm (x.2.1-x.1) (downEdge h e)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    norm_le_pi_norm x.2.2 (downSite h a)

def repeatPath (w : MicroEuler.Path n m) : MicroEuler.Path N M :=
  pack (fun e => MicroEuler.split w (downEdge h e))

omit [NeZero T] [NeZero l] [NeZero n] [NeZero m] in
theorem split_repeat (w : MicroEuler.Path n m) (e : SpatialEdge N M) :
    MicroEuler.split (repeatPath h w) e = MicroEuler.split w (downEdge h e) := split_pack e _

omit [NeZero T] [NeZero l] in
theorem repeat_position (A : Field n m) (w : MicroEuler.Path n m) (e : SpatialEdge N M) :
    MicroEuler.split (position (A ∘ downEdge h) (repeatPath h w)) e =
      MicroEuler.split (position A w) (downEdge h e) := by
  rw [split_position,split_repeat,split_position,Function.comp_apply]

omit [NeZero T] [NeZero l] in
theorem repeat_iteration (x : Input n m) (w : MicroEuler.Path n m) :
    iteration (repeatInput h x) (repeatPath h w) = repeatPath h (iteration x w) := by
  have g (e : SpatialEdge N M) :
      MicroEuler.split (iteration (repeatInput h x) (repeatPath h w)) e =
      MicroEuler.split (repeatPath h (iteration x w)) e := by
    rw [split_iteration,split_repeat,split_iteration]
    simp only [repeatInput,Function.comp_apply,acceleration,staple,forward,backward,
      repeat_position,split_repeat,downEdge,down_plus,down_minus]
  apply ContinuousMap.ext
  intro t
  funext e
  exact congrArg (fun u : Line => u t) (g e)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
