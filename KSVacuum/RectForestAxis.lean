import KSVacuum.EllipticHalfOpen
import KSVacuum.CombinedDraw
import KSVacuum.ForestHaar

/-!
# A single axis of a rectangular forest with the manuscript knot positions
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open Uneven Uneven.Slab Uneven.Slab.Elliptic
variable {k n m l r N M T : ℕ} [NeZero n] [NeZero m] [NeZero l]
  [NeZero N] [NeZero M] [NeZero T]

structure Partition (k N n : ℕ) where
  axis : AxisMap k
  periodic : axis.Repeats n N
  short : ∀ i : ℤ, axis.t (i+1) - axis.t i ≤ (k:ℤ)+1
  even : 2 ∣ n
  large : 100 ≤ k

def ofGrid (g : KSVacuum.Grid N n) (h : g.pitch = k) (e : 2 ∣ n) (p : 100 ≤ k) :
    Partition k N n where
  axis := {
    admissible := Or.inr p
    t := g.knot
    span i := by
      have q := g.knot_step i
      constructor <;> omega
    pos i a := g.knot i + shift a
    inside i a := by
      have u := g.knot_step (i-1)
      rw [sub_add_cancel] at u
      have v := g.knot_step i
      have := Uneven.support a
      constructor <;> omega
    close i a := by
      rw [add_sub_cancel_left,sub_self,abs_zero,mul_zero]
      positivity }
  periodic := {
    knot := g.knot_period
    sample j a := by
      change g.knot (j+n) + shift a = g.knot j + shift a + N
      rw [g.knot_period,add_right_comm] }
  short i := by
    change g.knot (i+1) - g.knot i ≤ _
    have := g.knot_step i
    omega
  even := e
  large := p

variable (a : Partition k N n) (x : ZMod N) (i : ZMod n)

def Partition.owner (x : ZMod N) : ZMod n := cellIndex a.axis n x
def Partition.base (i : ZMod n) : ZMod N := knot a.axis N i
def Partition.coord (x : ZMod N) : ℕ := ((x.val:ℤ) - a.axis.t (a.axis.cell x.val)).toNat
def Partition.length (i : ZMod n) : ℕ := (a.axis.t (i.val+1) - a.axis.t i.val).toNat

omit [NeZero n] in
theorem Partition.owner_cast (z : ℤ) : a.owner z = (a.axis.cell z : ZMod n) :=
  cell_cast a.periodic z

omit [NeZero N] in
theorem Partition.base_cast (z : ℤ) : a.base z = (a.axis.t z : ZMod N) :=
  knot_cast a.periodic z

omit [NeZero n] in
theorem Partition.coord_cast (z : ℤ) :
    a.coord z = (z - a.axis.t (a.axis.cell z)).toNat := by
  have p : Function.Periodic (fun j => (j - a.axis.t (a.axis.cell j)).toNat) (N:ℤ) :=
    fun j => by simp only [a.periodic.cell,a.periodic.knot,add_sub_add_right_eq_sub]
  exact periodic_value p z

omit [NeZero N] in
theorem Partition.length_cast (z : ℤ) :
    a.length z = (a.axis.t (z+1) - a.axis.t z).toNat := by
  have p : Function.Periodic (fun j => (a.axis.t (j+1) - a.axis.t j).toNat) (n:ℤ) :=
    fun j => by dsimp only; rw [add_right_comm,a.periodic.knot,a.periodic.knot,add_sub_add_right_eq_sub]
  exact periodic_value p z

end KSVacuum.Haar.Forest.Rect
