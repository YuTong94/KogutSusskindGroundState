import KSVacuum.MicroHeatDyadicBound
import KSVacuum.MicroHeatInflate

/-!
# Pointwise magnetic error in a single midpoint refinement
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

theorem exp_loss {x : ℝ} (hx : x ≤ 0) (y : ℝ) : exp x - exp y ≤ |x-y| := by
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,show x+(y-x) = y by ring] at a
  have b := (mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (exp_pos x).le).trans
    (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr hx))
  linarith only [a,b]

theorem exp_gap {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x - exp y| ≤ |x-y| := by
  have h := exp_loss hy x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith only [h],exp_loss hx y⟩

variable {I : Type} [Fintype I] {V : LinkField I → ℝ} {a s K : ℝ}

def stepArgument (a s : ℝ) (V : LinkField I → ℝ) (P Q : LinkField I) :=
  -(s/(2*a)) * (V P + V Q)

theorem argument_form (a s : ℝ) (V : LinkField I → ℝ) (P Q : LinkField I) :
    magneticStep a s V P Q = exp (stepArgument a s V P Q) * freeDensity (a*s) P Q := by
  rw [magneticStep,stepArgument,mul_add,exp_add]
  ring

variable (ha : 0 < a) (hs : 0 < s) (p : ∀ Z, 0 ≤ V Z)
include ha hs p

omit [Fintype I] in
theorem argument_nonpos (P Q : LinkField I) : stepArgument a s V P Q ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (add_nonneg (p P) (p Q))

theorem argument_loss (lip : ∀ P Q, |V P - V Q| ≤ K * displacement P Q)
    (P Z Q : LinkField I) :
    |exp (stepArgument a (s/2) V P Z + stepArgument a (s/2) V Z Q) -
      exp (stepArgument a s V P Q)| ≤
      s/(4*a) * K * (displacement P Z + displacement Z Q) := by
  have u := argument_nonpos ha (half_pos hs) p
  apply (exp_gap (add_nonpos (u P Z) (u Z Q)) (argument_nonpos ha hs p P Q)).trans
  have e : stepArgument a (s/2) V P Z + stepArgument a (s/2) V Z Q -
      stepArgument a s V P Q = s/(4*a) * ((V P-V Z) + (V Q-V Z)) := by
    unfold stepArgument
    ring
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < s/(4*a)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_sub_comm (V Q)]
  exact add_le_add (lip P Z) (lip Z Q)

end KSVacuum.Physical.PW.Micro
