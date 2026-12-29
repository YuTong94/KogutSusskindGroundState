import KSVacuum.CoverKernelRunMesh

/-!
# Independent first words for rectangular spatial periods
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

variable {X Y q r l m n j i : ℕ}

structure RectPlan (X Y q r l m n j : ℕ) where
  q_pos : 0 < q
  r_pos : 0 < r
  l_pos : 0 < l
  east_even : 2 ∣ q
  north_even : 2 ∣ r
  temporal : 2 ∣ l
  large : 100 ≤ m
  lower : m ≤ n
  upper : n ≤ m^2
  east : Partition n X (q*m^j)
  north : Partition n Y (r*m^j)
  east_ordinary : Ordinary east
  north_ordinary : Ordinary north

namespace RectPlan

variable {Z k L : ℕ}

def ofWord (u : Pattern k) (e : 2 ∣ L) (h : ∀ i, u.p (i+L) = u.p i + Z) :
    Partition k Z L where
  axis := {
    admissible := Or.inr u.large
    t := u.p
    span i := by
      have a := u.large
      have := u.step i
      constructor <;> omega
    pos i a := u.p i + KSVacuum.shift a
    inside i a := by
      have b := u.step (i-1)
      rw [sub_add_cancel] at b
      have d := u.step i
      have := Uneven.support a
      constructor <;> omega
    close i a := by
      rw [add_sub_cancel_left,sub_self,abs_zero,mul_zero]
      positivity }
  periodic := {
    knot := h
    sample i a := by
      change u.p (i+L) + KSVacuum.shift a = u.p i + KSVacuum.shift a + Z
      rw [h,add_right_comm] }
  short i := by
    change u.p (i+1) - u.p i ≤ _
    have := u.step i
    omega
  even := e
  large := u.large

variable (a : RectPlan X Y q r l m n j)
include a

theorem m_pos : 0 < m := lt_of_lt_of_le (by decide) a.large
theorem n_pos : 0 < n := a.m_pos.trans_le a.lower
theorem east_pos (i : ℕ) : 0 < q*m^i := Nat.mul_pos a.q_pos (pow_pos a.m_pos i)
theorem north_pos (i : ℕ) : 0 < r*m^i := Nat.mul_pos a.r_pos (pow_pos a.m_pos i)
theorem temporal_pos (i : ℕ) : 0 < l*m^i := Nat.mul_pos a.l_pos (pow_pos a.m_pos i)

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
