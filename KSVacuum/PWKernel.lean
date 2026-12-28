import KSVacuum.PWHighest

/-!
# Coherent powers and the unit-quaternion Haar kernel
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Measurement.Fourier Quadrature
local notation "χ" => Measurement.Fourier.turn
variable {m n : ℕ}

theorem remove_left (h : m ≤ n) (l r : GroupQ) :
    (∫ q, conj (A q)^n * A (l*(q*r))^m ∂probability) =
      if n = m then (∫ q, conj (A q)^n * (A l*A (q*r))^n ∂probability) else 0 := by
  let F (q : GroupQ) := A l * A (q*r)
  let G (q : GroupQ) := -(B l * conj (B (q*r)))
  have hf (x : ℝ) (q : GroupQ) : F (shift true x q) = χ x * F q := by
    change A l * A (torus x*q*r) = _
    rw [mul_assoc,A_mul,torus_A,torus_B,zero_mul,sub_zero]
    exact mul_left_comm _ _ _
  have hg (x : ℝ) (q : GroupQ) : G (shift true x q) = conj (χ x) * G q := by
    change -(B l * conj (B (torus x*q*r))) = _
    rw [mul_assoc,B_mul,torus_A,torus_B,zero_mul,add_zero,map_mul]
    unfold G
    ring
  have a (q : GroupQ) : A (l*(q*r)) = F q + G q := A_mul _ _
  simp_rw [a]
  have f : Continuous F := continuous_const.mul
    (continuous_A.comp (continuous_id.mul continuous_const))
  have g : Continuous G := (continuous_const.mul
    (continuous_B.comp (continuous_id.mul continuous_const)).star).neg
  exact highest true F G hf hg h f g

theorem remove_right (n : ℕ) (l r : GroupQ) :
    (∫ q, conj (A q)^n * (A l*A (q*r))^n ∂probability) =
      ∫ q, conj (A q)^n * (A l*(A q*A r))^n ∂probability := by
  let F (q : GroupQ) := A l * (A q*A r)
  let G (q : GroupQ) := -(A l * (B q*conj (B r)))
  have hf (x : ℝ) (q : GroupQ) : F (shift false x q) = χ x * F q := by
    unfold F
    rw [shift_A]
    ring
  have hg (x : ℝ) (q : GroupQ) : G (shift false x q) = conj (χ x) * G q := by
    simp only [G,shift,Bool.false_eq_true,ite_false,B_mul,torus_A,torus_B,mul_zero,zero_add]
    ring
  have a (q : GroupQ) : A l*A (q*r) = F q + G q := by rw [A_mul,mul_sub]; rfl
  simp_rw [a]
  exact (highest false F G hf hg (le_refl n) (by unfold F; fun_prop)
    (by unfold G; fun_prop)).trans (ite_eq_left rfl)

theorem diagonal (n : ℕ) (l r : GroupQ) :
    (∫ q, conj (A q)^n * (A l*(A q*A r))^n ∂probability) =
      (A l*A r)^n/((n:ℂ)+1) := by
  have h (q : GroupQ) : conj (A q)^n * (A l*(A q*A r))^n =
      (A l*A r)^n * (↑(Hopf.t q^n):ℂ) := by
    rw [← norm_A,Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  simp_rw [h]
  rw [integral_const_mul,integral_complex_ofReal,Hopf.moment]
  push_cast
  ring

theorem kernel (h : m ≤ n) (l r : GroupQ) :
    (∫ q, conj (A q)^n * A (l*(q*r))^m ∂probability) =
      if n = m then (A l*A r)^n/((n:ℂ)+1) else 0 := by
  rw [remove_left h,remove_right,diagonal]

end KSVacuum.Physical.PW
