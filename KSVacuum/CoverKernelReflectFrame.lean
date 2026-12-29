import KSVacuum.RegularUpperPair

/-!
# Independent changes of temporal frame on a rectangular plane
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

abbrev Layer (N M : ℕ) := SpatialEdge N M → GroupQ
abbrev Frames (N M : ℕ) := SpatialSite N M → GroupQ
abbrev normalLaw (N M : ℕ) [NeZero N] [NeZero M] := product probability (SpatialSite N M)

variable {N M : ℕ} [NeZero N] [NeZero M] (A B : Layer N M) (g h : Frames N M)

def twist (g : Frames N M) (A : Layer N M) : Layer N M :=
  fun e => g e.1 * A e * (g (e.1+spatialStep e.2))⁻¹

omit [NeZero N] [NeZero M] in
theorem twist_continuous : Continuous (uncurry (@twist N M)) := by
  unfold uncurry twist
  fun_prop

omit [NeZero N] [NeZero M] in
theorem twist_mul : twist (g*h) A = twist g (twist h A) := by
  funext e
  simp only [twist,Pi.mul_apply,mul_inv_rev,mul_assoc]

omit [NeZero N] [NeZero M] in
theorem twist_one : twist 1 A = A := by
  funext e
  simp [twist]

theorem twist_law :
    MeasurePreserving (twist g) (planeLaw N M) (planeLaw N M) :=
  reframe_preserves probability (fun e : SpatialEdge N M => g e.1)
    (fun e => g (e.1 + spatialStep e.2))

theorem frames_left :
    MeasurePreserving (fun h => g*h) (normalLaw N M) (normalLaw N M) :=
  measurePreserving_pi (fun _ => probability) (fun _ => probability)
    (fun i => measurePreserving_mul_left probability (g i))

theorem frames_right :
    MeasurePreserving (fun h => h*g) (normalLaw N M) (normalLaw N M) :=
  measurePreserving_pi (fun _ => probability) (fun _ => probability)
    (fun i => measurePreserving_mul_right probability (g i))

def normal {T : ℕ} (U : Edge N M T → GroupQ) (t : ZMod T) : Frames N M :=
  fun x => U (point x t,2)

omit [NeZero N] [NeZero M] in
theorem back_twist {T : ℕ} (U : Edge N M T → GroupQ) (t : ZMod T) :
    back U t = twist (normal U t) (plane U (t+1)) := by
  funext e
  simp only [back,twist,normal,plane,point_space]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
