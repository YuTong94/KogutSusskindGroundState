import KSVacuum.EllipticCoverLetters

/-!
# The centered padding agrees on the retained interval and has the required period
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

def lineSum (f : ℤ → ℤ) (i : ℤ) :=
  (∑ z ∈ range i.toNat, f z) - ∑ z ∈ range (-i).toNat, f (-(z:ℤ)-1)

theorem lineSum_delta (f : ℤ → ℤ) (i : ℤ) :
    lineSum f (i+1) - lineSum f i = f i := by
  rw [lineSum,lineSum]
  rcases le_or_gt 0 i with h|h
  · rw [show (i+1).toNat = i.toNat+1 by omega,sum_range_succ,
      show (-(i+1)).toNat = (-i).toNat by omega,Int.toNat_of_nonneg h]
    omega
  rw [show i.toNat = (i+1).toNat by omega,show (-i).toNat = (-(i+1)).toNat+1 by omega,
    sum_range_succ,show -((-(i+1)).toNat:ℤ) - 1 = i by omega]
  omega

variable (s : Pattern n)

def pad (L : ℕ) : Pattern n where
  large := s.large
  p i := s.p 0 + lineSum (paddedLetter s L) i
  step i := by
    rw [add_sub_add_left_eq_sub,lineSum_delta]
    exact admissible s L i

theorem pad_zero (L : ℕ) : (pad s L).p 0 = s.p 0 := by simp [pad,lineSum]

theorem pad_step (L : ℕ) (i : ℤ) :
    (pad s L).p (i+1) - (pad s L).p i = paddedLetter s L i := by
  rw [pad,add_sub_add_left_eq_sub,lineSum_delta]

theorem pad_agrees (hi : -(L:ℤ) ≤ i) (hj : i ≤ L) : (pad s L).p i = s.p i := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => exact pad_zero s L
  | succ i h ih =>
    have a := pad_step s L i
    rw [retained s (by omega) (by omega),letter,ih (by omega) (by omega)] at a
    omega
  | pred i h ih =>
    have a := pad_step s L (i-1)
    rw [retained s (by omega) (by omega),letter,sub_add_cancel,ih (by omega) (by omega)] at a
    omega

theorem paired (h : 0 < L) (i : ℤ) :
    (pad s L).p (i+2*L) + (pad s L).p i =
      (pad s L).p (2*L) + (pad s L).p 0 + (2*n+1)*i := by
  have a (j : ℤ) :
      (pad s L).p (j+1+2*L) + (pad s L).p (j+1) =
      (pad s L).p (j+2*L) + (pad s L).p j + (2*n+1) := by
    rw [add_right_comm j 1]
    have z := complement s h j
    rw [← pad_step,← pad_step] at z
    omega
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i _ ih => rw [a,ih,mul_add,mul_one,add_assoc]
  | pred i _ ih =>
    have b := a (i-1)
    rw [sub_add_cancel] at b
    rw [mul_sub,mul_one]
    omega

theorem pad_period (h : 0 < L) (i : ℤ) :
    (pad s L).p (i+4*L) = (pad s L).p i + (4*L*n+2*L) := by
  have a := paired s h (i+2*L)
  rw [show i+2*L+2*L = i+4*L by omega] at a
  linear_combination a - paired s h i

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
