import KSVacuum.PWPhase

/-!
# Extraction of the highest torus weight by Haar averaging
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Measurement.Fourier Quadrature
local notation "χ" => Measurement.Fourier.turn

variable {n m r : ℕ} (i : Bool) (F G : GroupQ → ℂ)
  (hf : ∀ x q, F (shift i x q) = χ x * F q)
  (hg : ∀ x q, G (shift i x q) = conj (χ x) * G q)

include hf hg in
theorem vanish (h : r < n) (m : ℕ) :
    (∫ q, conj (A q)^n * (F q^r * G q^m) ∂probability) = 0 := by
  have b : (r:ℝ) < n := by exact_mod_cast h
  have k : (r:ℝ) - n - m ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  apply cancel _ i k
  intro x q
  rw [shift_A,map_mul,hf,hg,mul_pow,mul_pow,mul_pow,← turn_neg,← turn_nat,← turn_nat,
    ← turn_nat,show ((r:ℝ)-n-m)*x = n*(-x) + r*x + m*(-x) by ring,turn_add,turn_add]
  ring

include hf hg in
theorem highest (h : m ≤ n) (f : Continuous F) (g : Continuous G) :
    (∫ q, conj (A q)^n * (F q+G q)^m ∂probability) =
      if n = m then (∫ q, conj (A q)^n * F q^n ∂probability) else 0 := by
  simp only [add_pow,mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun _ _ => Hopf.int_compact (by fun_prop))]
  have u (r : ℕ) (l : r < n) :
      (∫ q, conj (A q)^n * F q^r * G q^(m-r) * (m.choose r:ℂ) ∂probability) = 0 := by
    simp_rw [integral_mul_const,mul_assoc (conj _ ^ _)]
    rw [vanish i F G hf hg l,zero_mul]
  by_cases e : n = m
  · subst n
    rw [ite_eq_left rfl,sum_eq_single_of_mem m (mem_range.mpr (by omega))
      (fun r hr ne => u r (by have := mem_range.mp hr; omega))]
    simp
  rw [ite_eq_right e]
  exact sum_eq_zero fun r hr => u r (by have := mem_range.mp hr; omega)

end KSVacuum.Physical.PW
