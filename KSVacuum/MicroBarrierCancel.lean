import KSVacuum.MicroBarrierLinear

/-!
# Cancellations through order three and the exact omitted polynomial
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

/-- The coefficient of the common factor `-a^4/2`. All ten ordered
gradient pairs of combined degree at least three are retained. -/
def omitted (a D : ℝ) (Q : ℕ → ℕ → ℝ) :=
  D + (Q 0 3 + Q 1 2 + Q 2 1 + Q 3 0) +
    a * ((Q 1 3 + Q 2 2 + Q 3 1) + a * ((Q 2 3 + Q 3 2) + a * Q 3 3))

theorem mix_four (a x : ℝ) (f : ℕ → ℝ) :
    mix a x f = (-1/a) * x + (f 0 + a*f 1 + a^2*f 2 + a^3*f 3) := by
  simp [mix,sum_range_succ]

theorem cancel {a : ℝ} (ha : 0 < a) (m s v x d y : ℝ)
    (T D P : ℕ → ℝ) (Q : ℕ → ℕ → ℝ)
    (hj : x + 1/2*y = v) (z : T 0 + P 0 = -(d - 3*m/s)/2)
    (p : ∀ j, j < 3 → T (j+1) + P (j+1) =
      (D j + ∑ i ∈ range (j+1), Q i (j-i))/2) :
    (-3*m/(2*s) + mix a x T) -
      a/2 * (mix a d D + mix a (mix a y P) (fun i => mix a (P i) (fun j => Q j i))) +
      v/a = -a^4/2 * omitted a (D 3) Q := by
  have q₀ : T 0 = -(d - 3*m/s)/2 - P 0 := eq_sub_of_add_eq z
  have q₁ : T 1 = (D 0 + Q 0 0)/2 - P 1 := by
    simpa using eq_sub_of_add_eq (p 0 (by decide))
  have q₂ : T 2 = (D 1 + (Q 0 1 + Q 1 0))/2 - P 2 := by
    simpa [sum_range_succ] using eq_sub_of_add_eq (p 1 (by decide))
  have q₃ : T 3 = (D 2 + (Q 0 2 + Q 1 1 + Q 2 0))/2 - P 3 := by
    simpa [sum_range_succ] using eq_sub_of_add_eq (p 2 (by decide))
  simp only [mix_four,omitted,q₀,q₁,q₂,q₃,← hj]
  rw [show -3*m/(2*s) = -(3*m/s)/2 by ring]
  generalize 3*m/s = b
  field_simp
  ring

end Barrier

end KSVacuum.Physical.PW.Micro
