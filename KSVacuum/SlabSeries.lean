import KSVacuum.SlabCotangent
import Mathlib.NumberTheory.ZetaValues

/-!
# Splitting the stiffness into odd and even massive resolvents
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {c p t : ℝ}

def denominator (c p : ℝ) (n : ℕ) := (c*p)^2 + ((n+1:ℝ)*π)^2
def fractionTerm (c p : ℝ) (n : ℕ) := 4*c / denominator c p n

def total (c p : ℝ) :=
  if p = 0 then 2*c/3 else 2/p * (cosh (c*p) / sinh (c*p) - 1 / (c*p))

theorem denominator_pos (c p : ℝ) (n : ℕ) : 0 < denominator c p n := by
  unfold denominator
  positivity

theorem total_zero (c : ℝ) : HasSum (fractionTerm c 0) (2*c/3) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp at h
  have k := h.mul_left (4*c/π^2)
  rw [show 4*c/π^2 * (π^2/6) = 2*c/3 by have := pi_pos; field_simp; ring] at k
  refine k.congr_fun fun n => ?_
  simp [fractionTerm, denominator, mul_pow]
  field_simp

theorem total_series (hc : 0 < c) (hp : 0 ≤ p) :
    HasSum (fractionTerm c p) (total c p) := by
  rcases hp.eq_or_lt with rfl|hp
  · simpa [total] using total_zero c
  rw [total, ite_eq_right hp.ne']
  have k := (coth_fractions (mul_pos hc hp)).mul_left (2/p)
  refine k.congr_fun fun n => ?_
  unfold fractionTerm denominator
  field_simp
  ring

theorem fractionTerm_double (c p : ℝ) (n : ℕ) :
    fractionTerm c p (2*n+1) = fractionTerm (c/2) p n / 2 := by
  have z : denominator c p (2*n+1) = 4 * denominator (c/2) p n := by
    simp only [denominator, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [fractionTerm,z,fractionTerm]
  ring

theorem even_series (hc : 0 < c) (hp : 0 ≤ p) :
    HasSum (fun n : ℕ => fractionTerm c p (2*n+1)) (total (c/2) p / 2) :=
  ((total_series (half_pos hc) hp).div_const 2).congr_fun (fractionTerm_double c p)

theorem odd_series (hc : 0 < c) (hp : 0 ≤ p) :
    HasSum (fun n : ℕ => fractionTerm c p (2*n)) (total c p - total (c/2) p / 2) := by
  have h := total_series hc hp
  have s := h.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by
    intro i j hij; dsimp at hij; omega)
  have e := h.unique (HasSum.even_add_odd s.hasSum (even_series hc hp))
  rw [e, add_sub_cancel_right]
  exact s.hasSum

theorem split_total (hc : 0 < c) (hp : 0 ≤ p) (t : ℝ) :
    stiffness c p t = (1+t)*total c p - t*total (c/2) p := by
  rcases hp.eq_or_lt with rfl|h
  · simp [stiffness,total]; ring
  rw [stiffness,ite_eq_right h.ne',total,ite_eq_right h.ne',total,ite_eq_right h.ne']
  have s := sinh_pos_iff.mpr (mul_pos (half_pos hc) h)
  have s' := sinh_pos_iff.mpr (mul_pos hc h)
  have f : sinh (c*p) = 2*sinh (c/2*p)*cosh (c/2*p) := by
    rw [show c*p = 2*(c/2*p) by ring,sinh_two_mul]
  have u : (cosh (c*p)+1)*sinh (c/2*p) = sinh (c*p)*cosh (c/2*p) := by
    rw [f,show c*p = 2*(c/2*p) by ring,cosh_two_mul,sinh_sq]
    ring
  field_simp
  rw [show c/2*p = p*c/2 by ring, mul_comm c p] at u
  linear_combination -c * p * t * u

end KSVacuum.Uneven.Slab
