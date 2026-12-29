import KSVacuum.MicroHeatSpectral

/-!
# Integrating a single spectral shell against an arbitrary spin coefficient
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

@[fun_prop] theorem shell_left (n : ℕ) (p : GroupQ) :
    Continuous (fun q => shell n p q) := by unfold shell; fun_prop

@[fun_prop] theorem shell_right (n : ℕ) (q : GroupQ) :
    Continuous (fun p => shell n p q) := by
  have h : Continuous (fun p => conj (shell n q p)) := (shell_left n q).star
  simpa only [shell_flip] using h

theorem shell_pair (n : ℕ) (p : GroupQ) {g : GroupQ → ℂ} (hg : Continuous g) :
    (∫ z, shell n p z * g z ∂probability) =
      ∑ i : At n, ∑ j : At n, psi i j p * bracket (psi i j) g := by
  simp only [shell,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun _ _ => int_compact (by fun_prop))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun _ _ => int_compact (by fun_prop))]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

theorem shell_action (n : ℕ) (p : GroupQ) {m : ℕ} (r s : At m) :
    (∫ z, shell n p z * psi r s z ∂probability) =
      if n = m then psi r s p else 0 := by
  rw [shell_pair n p (continuous_psi r s)]
  rcases lt_trichotomy n m with h|h|h
  · rw [ite_eq_right h.ne]
    have z (i j : At n) : bracket (psi i j) (psi r s) = 0 := by
      rw [bracket_flip,psi_zero h,map_zero]
    simp [z]
  · subst n
    simp [psi_gram,ite_and]
  simp [h.ne',psi_zero h]

end KSVacuum.Physical.PW.Micro
