import KSVacuum.WeakMaxwellShift

/-!
# The finite readout lifts to the correct coarse rotation on every sheet
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable (P : Mesh k N M T n m l)

private theorem knot_all {f : ℤ → ℤ} {a b : ℤ} (h : ∀ x, f (x+a) = f x+b)
    (r x : ℤ) : f (x+r*a) = f x+r*b := by
  have e : Function.Periodic (fun i : ℤ => f (x+i*a)-i*b) 1 := by
    intro i
    simp only [add_mul,one_mul,← add_assoc,h]
    abel
  have u := e.int_mul r 0
  simp only [Int.cast_id,mul_one,zero_add,zero_mul,add_zero,sub_zero] at u
  exact sub_eq_iff_eq_add.mp u

theorem meshStride (d : Energy.Lattice) :
    Mesh.TimeMove P (Energy.stride l n m d) (Energy.stride T N M d) :=
  ⟨knot_all P.east.periodic.knot d.2.1,knot_all P.north.periodic.knot d.2.2,
    knot_all P.time.periodic.knot d.1⟩

theorem Winding.block {Ω : GroupQ} {W : Index → ℍ} (w : Winding N M T Ω W) :
    Winding n m l Ω (readCover P W) :=
  fun d e => moved_read (R := (turn (Ω^d.1)).toLinearMap) (w d) P (meshStride P d) e

variable [NeZero T] [NeZero n] [NeZero m] [NeZero l]

theorem unfold_read (Ω : GroupQ) (A : Edge N M T → ℍ) :
    unfoldField Ω (read P Ω A) = readCover P (unfoldField Ω A) :=
  Winding.recover _ _ ((winding A Ω).block P)

theorem untwisted (A : Edge N M T → ℍ) :
    read P 1 A = Linearized.read P A := by
  have e := unfold_read P 1 A
  rw [unwind_first,unwind_first,flat_read] at e
  exact (restrict_unfold _ 1).symm.trans
    ((congrArg (restrictField n m l) (show unfoldField 1 (read P 1 A) =
      unfoldField 1 (Linearized.read P A) by rw [unwind_first,unwind_first,e])).trans
      (restrict_unfold _ 1))

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
