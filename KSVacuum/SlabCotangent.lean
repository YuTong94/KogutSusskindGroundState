import KSVacuum.SlabStiffness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# The real partial fractions for the two hyperbolic coefficients
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open Complex

def imaginary (x : ℝ) : ℂ := (x:ℂ) / π * I

variable {x : ℝ}

theorem imag_nonintegral (hx : 0 < x) : imaginary x ∈ integerComplement := by
  rw [mem_integerComplement_iff]
  rintro ⟨n,e⟩
  have h := congrArg Complex.im e
  simp [imaginary, ← ofReal_div] at h
  exact (div_pos hx Real.pi_pos).ne h

theorem imaginary_cot (hx : 0 < x) :
    I / (π:ℂ) * (π * cot (π * imaginary x) - 1 / imaginary x) =
    ((Real.cosh x / Real.sinh x - 1 / x : ℝ) : ℂ) := by
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hs : Complex.sinh (x:ℂ) ≠ 0 := by
    rw [← ofReal_sinh]
    exact ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hx).ne'
  rw [show (π:ℂ) * imaginary x = (x:ℂ)*I by unfold imaginary; field_simp,
    Complex.cot,cos_mul_I,sin_mul_I,imaginary]
  push_cast
  field_simp

theorem imaginary_term (hx : 0 < x) (n : ℕ) :
    I / (π:ℂ) * cotTerm (imaginary x) n =
      ((2*x / (x^2 + ((n+1:ℝ)*π)^2) : ℝ) : ℂ) := by
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [cotTerm_identity (imag_nonintegral hx), ← sq_sub_sq, imaginary, mul_pow, I_sq]
  push_cast
  have e : ((x:ℂ) / π)^2 * -1 - (n+1:ℂ)^2 =
      -((x:ℂ)^2 + ((n+1:ℂ) * π)^2)/π^2 := by field_simp; ring
  rw [e, one_div, inv_div, div_neg]
  field_simp
  ring_nf
  simp [I_sq]

theorem coth_fractions (hx : 0 < x) :
    HasSum (fun n : ℕ => 2*x / (x^2 + ((n+1:ℝ)*π)^2))
      (Real.cosh x / Real.sinh x - 1 / x) := by
  have s := summable_cotTerm (imag_nonintegral hx)
  have a : HasSum (cotTerm (imaginary x))
      (π * Complex.cot (π * imaginary x) - 1 / imaginary x) := by
    rw [cot_series_rep' (imag_nonintegral hx)]
    exact s.hasSum
  have k := a.mul_left (I / (π:ℂ))
  simp only [imaginary_cot hx, imaginary_term hx] at k
  exact hasSum_ofReal.mp k

end KSVacuum.Uneven.Slab
