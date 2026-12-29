import KSVacuum.RectGaugeTransport

/-!
# Consistent lifted coordinates throughout an unwrapped comparison window
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Finset TreeChart
variable {N M T R : ℕ} [NeZero N] [NeZero M] [NeZero T]
  (U : Edge N M T → GroupQ) (x y : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
variable {δ ε : ℝ}

def relative (x y : Vert N M T) :=
  ![(y.1-x.1).valMinAbs,(y.2.1-x.2.1).valMinAbs,(y.2.2-x.2.2).valMinAbs]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem arrives : arrive x (relative x y) = y := by
  rw [arrive,offsetAt,move_t,move_y,move_x]
  simp [relative,ZMod.coe_valMinAbs]

omit [NeZero M] [NeZero T] in
theorem short_axis {a b : ZMod N} (h : Around R a b) :
    (b-a).valMinAbs.natAbs ≤ R := by
  obtain ⟨j,q,rfl⟩ := h
  rw [add_sub_cancel_left]
  exact (Uneven.Slab.reduction_dist _).trans q

theorem relative_short (h : Near R x y) : InBox (relative x y) R := by
  intro i
  fin_cases i
  · exact short_axis h.east
  · exact short_axis h.north
  exact short_axis h.time

def FitsWindow (N M T R : ℕ) := 2*(R+1) < N ∧ 2*(R+1) < M ∧ 2*(R+1) < T

omit [NeZero M] [NeZero T] in
theorem short_cast {z : ℤ} (h : z.natAbs ≤ R+1) (p : 2*(R+1) < N) :
    (z : ZMod N).valMinAbs = z := by
  rw [ZMod.valMinAbs_spec]
  exact ⟨rfl,by rw [Set.mem_Ioc]; omega⟩

theorem relative_inverse (p : FitsWindow N M T R) (h : InBox z (R+1)) :
    relative x (arrive x z) = z := by
  rw [arrive,offsetAt,move_t,move_y,move_x]
  simp only [relative,add_sub_cancel_left,short_cast (h 0) p.1,short_cast (h 1) p.2.1,
    short_cast (h 2) p.2.2]
  funext i
  fin_cases i <;> rfl

theorem relative_step (p : FitsWindow N M T R) (h : Near R x y) :
    relative x (y + step i) = advanceAt i (relative x y) 1 := by
  let z := relative x y
  have a : InBox (advanceAt i z 1) (R+1) := by
    intro j
    have t : (z j).natAbs ≤ R := relative_short x y h j
    by_cases e : j = i
    · subst j
      rw [advanceAt,Function.update_self]
      omega
    rw [advanceAt,Function.update_of_ne e]
    omega
  have t := relative_inverse x _ p a
  rw [arrive_advance,shift_one,show arrive x z = y from arrives _ _] at t
  exact t

end KSVacuum.Haar.Forest.Rect.Mesh
