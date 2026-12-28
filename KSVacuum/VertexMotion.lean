import KSVacuum.EdgeMotion
import KSVacuum.VertexIndex

/-!
# A vertex rotation as the product of four link motions
-/

noncomputable section
open MeasureTheory
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Axis

variable {N : ℕ} (hn : 0 < N) (v : Vertex N)

def turnAt (t : ℝ) : Gauge N := fun s => rotation hn (x,v) t (s,x)

def fromVertex (a : Axis) := leftMotion hn (a,v)
def toVertex (a : Axis) := rightMotion hn (a,incoming hn a v)

def vertexMotion : Motion hn := ((fromVertex hn v x).combine (fromVertex hn v y)).combine
  ((toVertex hn v x).combine (toVertex hn v y))

theorem rotation_active (a : Axis) (t : ℝ) :
    rotation hn (a,v) t (v.1,a) = turnAt hn v t v.1 := by
  apply Subtype.ext
  change reprQ (rotation hn (a,v) t (edgeOf (a,v))) =
    reprQ (rotation hn (x,v) t (edgeOf (x,v)))
  rw [rotate_active,rotate_active,axis_color,axis_color]

theorem inactive (i : Generator N) (e : Edge N) (h : edgeOf i ≠ e) (t : ℝ) :
    rotation hn i t e = 1 := Subtype.ext (rotate_inactive hn i e h t)

theorem rotation_from (a : Axis) (s : Sites N) (t : ℝ) :
    rotation hn (a,v) t (s,a) = turnAt hn v t s := by
  by_cases h : v.1 = s
  · rw [← h,rotation_active]
  rw [inactive hn _ _ (by simp [edgeOf,h]),turnAt,inactive hn _ _ (by simp [edgeOf,h])]

theorem rotation_to (a : Axis) (s : Sites N) (t : ℝ) :
    rotation hn (a,incoming hn a v) t (s,a) = turnAt hn v t (target hn (s,a)) := by
  by_cases h : target hn (s,a) = v.1
  · have e := (target_iff hn a s v.1).mp h
    have f : s = (incoming hn a v).1 := e.symm
    rw [h]
    apply Subtype.ext
    have k : (s,a) = edgeOf (a,incoming hn a v) := Prod.ext f rfl
    change reprQ (rotation hn (a,incoming hn a v) t (s,a)) =
      reprQ (rotation hn (x,v) t (edgeOf (x,v)))
    rw [k,rotate_active,rotate_active,axis_color,axis_color]
    rfl
  have e : (incoming hn a v).1 ≠ s := mt (target_iff hn a s v.1).mpr h
  rw [inactive hn _ _ (by simp [edgeOf,e]),turnAt,inactive hn _ _ (by simp [edgeOf,Ne.symm h])]

theorem joint_from (t : ℝ) (U : Config N) (e : Edge N) :
    shift hn (y,v) t (shift hn (x,v) t U) e = turnAt hn v t e.1 * U e := by
  obtain ⟨s,a⟩ := e
  cases a with
  | x =>
    simp only [shift,Pi.mul_apply,inactive hn (y,v) (s,x) (by simp [edgeOf]),
      one_mul,rotation_from]
  | y =>
    simp only [shift,Pi.mul_apply,inactive hn (x,v) (s,y) (by simp [edgeOf]),
      one_mul,rotation_from]

theorem joint_to (t : ℝ) (U : Config N) (e : Edge N) :
    rightShift hn (y,incoming hn y v) t (rightShift hn (x,incoming hn x v) t U) e =
      U e * (turnAt hn v t (target hn e))⁻¹ := by
  obtain ⟨s,a⟩ := e
  cases a with
  | x =>
    simp only [rightShift,Pi.mul_apply,Pi.inv_apply,
      inactive hn (y,incoming hn y v) (s,x) (by simp [edgeOf]),inv_one,mul_one,rotation_to]
  | y =>
    simp only [rightShift,Pi.mul_apply,Pi.inv_apply,
      inactive hn (x,incoming hn x v) (s,y) (by simp [edgeOf]),inv_one,mul_one,rotation_to]

theorem vertex_acts (t : ℝ) : Acts (vertexMotion hn v) t (transform hn (turnAt hn v t)) := by
  let l := (left_acts hn (x,v) t).combine (left_acts hn (y,v) t)
  let r := (right_acts hn (x,incoming hn x v) t).combine (right_acts hn (y,incoming hn y v) t)
  have h := l.combine r
  have e : (rightShift hn (y,incoming hn y v) t ∘ rightShift hn (x,incoming hn x v) t) ∘
      (shift hn (y,v) t ∘ shift hn (x,v) t) = transform hn (turnAt hn v t) := by
    funext U e
    simp only [Function.comp_apply,joint_to,joint_from]
    rfl
  rw [e] at h
  exact h

theorem vertex_op (t : ℝ) (w : Hilbert N) :
    (vertexMotion hn v).op t w = pull hn (turnAt hn v t) w :=
  Lp.ext (((vertex_acts hn v t).value w).trans (pull_ae hn _ _).symm)

def vertexD (w : States hn .full) := (vertexMotion hn v).rate w

theorem vertex_derivative (w : States hn .full) :
    HasDerivAt (fun t => pull hn (turnAt hn v t) w.val) (vertexD hn v w) 0 := by
  simp_rw [← vertex_op]
  exact (vertexMotion hn v).diff w

end KSVacuum.Physical
