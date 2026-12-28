import KSVacuum.PWByParts

/-!
# Vanishing of all moments with an odd coordinate power
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Quadrature.Hopf

variable {r s t u : ℕ}

theorem transfer_zero (M : ℕ → ℕ → ℝ)
    (h : ∀ i j : ℕ, ((i:ℝ)+1)*M i (j+1) = j*M (i+2) (j-1))
    (hs : Odd s) (r : ℕ) : M r s = 0 := by
  obtain ⟨n,rfl⟩ := hs
  induction n generalizing r with
  | zero =>
    have m := h r 0
    rw [Nat.cast_zero,zero_mul] at m
    exact (mul_eq_zero.mp m).resolve_left (by positivity)
  | succ n ih =>
    have m := h r (2*(n+1))
    rw [show 2*(n+1)-1 = 2*n+1 by omega,ih, mul_zero] at m
    exact (mul_eq_zero.mp m).resolve_left (by positivity)

theorem odd_b (hs : Odd s) : moment r s t u = 0 :=
  transfer_zero (fun i j => moment i j t u) (fun i j => transfer_b i j t u) hs r

theorem odd_c (ht : Odd t) : moment r s t u = 0 :=
  transfer_zero (fun i j => moment i s j u) (fun i j => transfer_c i s j u) ht r

theorem odd_d (hu : Odd u) : moment r s t u = 0 :=
  transfer_zero (fun i j => moment i s t j) (fun i j => transfer_d i s t j) hu r

theorem odd_a (hr : Odd r) : moment r s t u = 0 := by
  rcases Nat.even_or_odd s with hs|hs
  · have m := unchanged 0 (π/2) (fun q => a q ^ r * axis 0 q ^ s * axis 1 q ^ t * axis 2 q ^ u)
    have h (q : GroupQ) := twist_formula 0 (π/2) q
    simp only [(h _).1,(h _).2,stationary_axis 0 1 (by decide),
      stationary_axis 0 2 (by decide),mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
      Real.cos_pi,Real.sin_pi,one_mul,zero_mul,zero_add,sub_zero,hr.neg_pow,hs.neg_pow,
      neg_mul, integral_neg] at m
    change -moment r s t u = moment r s t u at m
    linarith
  · exact odd_b hs

theorem moment_odd (h : Odd r ∨ Odd s ∨ Odd t ∨ Odd u) : moment r s t u = 0 := by
  rcases h with h|h|h|h
  · exact odd_a h
  · exact odd_b h
  · exact odd_c h
  · exact odd_d h

end KSVacuum.Physical.PW
