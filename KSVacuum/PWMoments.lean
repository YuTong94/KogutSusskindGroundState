import KSVacuum.PWRealMoment
import KSVacuum.PWOdd

/-!
# Exact rational Haar moments for the four coordinates of one link
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Quadrature.Hopf

variable {r s t u : ℕ}

theorem transfer_even (M : ℕ → ℕ → ℝ)
    (h : ∀ i j : ℕ, ((i:ℝ)+1)*M i (j+1) = j*M (i+2) (j-1))
    (r s : ℕ) :
    M (2*r) (2*s)*(factors 1 (r+s):ℝ) =
      (factors 1 r:ℝ)*factors 1 s*M (2*(r+s)) 0 := by
  induction s generalizing r with
  | zero => rw [add_zero,mul_zero,factors_zero,Nat.cast_one,mul_one,mul_comm]
  | succ s ih =>
    have z := h (2*r) (2*s+1)
    rw [show 2*s+1+1 = 2*(s+1) by omega,Nat.add_sub_cancel,
      show 2*r+2 = 2*(r+1) by omega] at z
    have k := ih (r+1)
    rw [show r+1+s = r+(s+1) by omega,factors_succ] at k
    rw [factors_succ]
    push_cast at z k ⊢
    apply mul_left_cancel₀ (show (2:ℝ)*r+1 ≠ 0 by positivity)
    rw [← mul_assoc, z, mul_assoc, k]
    ring

theorem even_b (r s : ℕ) :
    moment (2*r) (2*s) 0 0 =
    (factors 1 r:ℝ)*factors 1 s / factors 4 (r+s) := by
  have k := transfer_even (fun i j => moment i j 0 0) (fun i j => transfer_b i j 0 0) r s
  rw [real_moment] at k
  apply mul_right_cancel₀ (show (factors 1 (r+s):ℝ) ≠ 0 from
    (Nat.cast_pos.mpr (factors_pos _ _ (by decide))).ne')
  rw [k]
  ring

theorem even_c (r s t : ℕ) :
    moment (2*r) (2*s) (2*t) 0 =
    (factors 1 r:ℝ)*factors 1 s*factors 1 t / factors 4 (r+s+t) := by
  have k := transfer_even (fun i j => moment i (2*s) j 0) (fun i j => transfer_c i (2*s) j 0) r t
  rw [even_b,show r+t+s = r+s+t by omega] at k
  apply mul_right_cancel₀ (show (factors 1 (r+t):ℝ) ≠ 0 from
    (Nat.cast_pos.mpr (factors_pos _ _ (by decide))).ne')
  rw [k]
  ring

theorem moment_even (r s t u : ℕ) :
    moment (2*r) (2*s) (2*t) (2*u) =
    (factors 1 r:ℝ)*factors 1 s*factors 1 t*factors 1 u / factors 4 (r+s+t+u) := by
  have k := transfer_even (fun i j => moment i (2*s) (2*t) j)
    (fun i j => transfer_d i (2*s) (2*t) j) r u
  rw [even_c,show r+u+s+t = r+s+t+u by omega] at k
  apply mul_right_cancel₀ (show (factors 1 (r+u):ℝ) ≠ 0 from
    (Nat.cast_pos.mpr (factors_pos _ _ (by decide))).ne')
  rw [k]
  ring

end KSVacuum.Physical.PW
