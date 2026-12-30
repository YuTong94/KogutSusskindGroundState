import KSVacuum.WeakMaxwellRead
import KSVacuum.CoverKernelFineSlice

/-!
# Spatial signed paths of additive cover fields
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open scoped Quaternion
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open QuotientVolume

def horizontal (A : Index → ℍ) (t : ℤ) : Links :=
  fun v i => A (t,Slices.axis i,v)

theorem hop_axis (t : ℤ) (v : Site) (i : Axis) (b : ℤ) :
    hop (t,v) (Slices.axis i) b = (t,move v i b) := by cases i <;> rfl

private theorem cons_segment (A : Links) (v : Site) (i : Axis) (r : ℕ) :
    Linear.segment A v i (r+1) = A v i + Linear.segment A (move v i 1) i r := by
  induction r with
  | zero => simp [Linear.segment]
  | succ r ih =>
    rw [Linear.segment,ih,show Linear.segment A (move v i 1) i (r+1) =
      Linear.segment A (move v i 1) i r + A (move (move v i 1) i r) i from rfl,move_move,Nat.cast_succ,
      add_comm (1:ℤ),add_assoc]

variable (A : Index → ℍ) (t : ℤ) (v : Site) (i : Axis)

theorem ray_horizontal (r : ℕ) :
    (ray A (t,v) (Slices.axis i) r).sum = Linear.segment (horizontal A t) v i r := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    rw [ray,List.sum_cons,hop_axis,ih,cons_segment]
    rfl

theorem signed_horizontal (d : ℤ) :
    (signedRay A (t,v) (Slices.axis i) d).sum = Linear.line (horizontal A t) v i d := by
  cases d with
  | ofNat n => rw [signedRay,ray_horizontal,Linear.line,ite_eq_left (show 0 ≤ Int.ofNat n from Int.natCast_nonneg n)]; rfl
  | negSucc n =>
    rw [signedRay,reverse_sum,hop_axis,ray_horizontal,Linear.line,ite_eq_right (by omega)]
    rfl

theorem spur_horizontal (a b : ℤ) :
    spur A (t,v) a b = Linear.connector (horizontal A t) v (a,b) := by
  change (signedRay _ _ (Slices.axis .x) _).sum +
    (signedRay A (hop (t,v) (Slices.axis .x) a) (Slices.axis .y) b).sum = _
  rw [hop_axis,signed_horizontal,signed_horizontal]
  rfl

theorem bypass_horizontal (a b d : ℤ) :
    bypass A (t,v) (Slices.axis i) a b d = Linear.detour (horizontal A t) v i d (a,b) := by
  have p : hop (hop (t,v) 0 a) 1 b = (t,v+(a,b)) := rfl
  rw [bypass,p,hop_axis,spur_horizontal,spur_horizontal,signed_horizontal]
  rfl

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
