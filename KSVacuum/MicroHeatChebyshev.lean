import KSVacuum.MicroHeatSemigroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Character polynomial and its radial differential equation
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf Polynomial Polynomial.Chebyshev

theorem angular_U (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) π) :
    angular θ n = (U ℝ n).eval (cos θ) := by
  rw [← closure_Ioo pi_pos.ne] at hθ
  refine closure_minimal (s := Set.Ioo (0:ℝ) π)
    (t := {u | angular u n = (U ℝ n).eval (cos u)}) ?_
    (isClosed_eq (angular_continuous n) ((U ℝ n).continuous.comp continuous_cos)) hθ
  intro u hu
  apply mul_right_cancel₀ (sin_pos_of_pos_of_lt_pi hu.1 hu.2).ne'
  rw [mul_comm,angular_sin,U_real_cos,Int.cast_natCast]

theorem shell_polynomial (n : ℕ) (p q : GroupQ) :
    (shell n p q).re = ((n:ℝ)+1)*(U ℝ n).eval (a (q*p⁻¹)) := by
  rw [shell_symmetric,shell_angular,angular_U n (classAngle_range _),classAngle_cos]

theorem radial_equation (n : ℕ) (x : ℝ) :
    (1-x^2)*(U ℝ n).derivative.derivative.eval x - 3*x*(U ℝ n).derivative.eval x =
      -4*Test.weight n*(U ℝ n).eval x := by
  have h := one_sub_X_sq_mul_iterate_derivative_U_eval (n:ℤ) 0 x
  change (1-x^2)*(U ℝ n).derivative.derivative.eval x =
    (2 * (↑(0:ℕ):ℝ) + 3)*x*(U ℝ n).derivative.eval x -
      (((↑(n:ℤ):ℝ)+1)^2 - ((↑(0:ℕ):ℝ)+1)^2)*(U ℝ n).eval x at h
  rw [h,Test.weight]
  push_cast
  ring

end KSVacuum.Physical.PW.Micro
