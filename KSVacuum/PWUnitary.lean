import KSVacuum.PWRepresentation

/-!
# Sharp pointwise bound for normalized link functions
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

variable {n : ℕ}

theorem spin_rows (q : GroupQ) (r t : At n) :
    (∑ s, spin q r s * conj (spin q t s)) = if r = t then 1 else 0 := by
  rw [spin_pair,mul_inv_cancel,spin_one]

theorem spin_columns (q : GroupQ) (r t : At n) :
    (∑ s, conj (spin q s r) * spin q s t) = if r = t then 1 else 0 := by
  simpa only [spin_inv,starRingEnd_self_apply] using spin_rows q⁻¹ r t

theorem spin_row_norm (q : GroupQ) (r : At n) : ∑ s, ‖spin q r s‖^2 = 1 := by
  have h := spin_rows q r r
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,ite_true] at h
  exact_mod_cast h

theorem spin_column_norm (q : GroupQ) (s : At n) : ∑ r, ‖spin q r s‖^2 = 1 := by
  simpa only [spin_inv,RCLike.norm_conj] using spin_row_norm q⁻¹ s

theorem spin_bound (r s : At n) (q : GroupQ) : ‖spin q r s‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,← spin_row_norm q r]
  exact single_le_sum (f := fun s => ‖spin q r s‖^2) (fun i _ => sq_nonneg _) (mem_univ _)

theorem psi_bound (r s : At n) (q : GroupQ) :
    ‖psi r s q‖ ≤ Real.sqrt ((n:ℝ)+1) := by
  rw [psi_spin,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (spin_bound _ _ _)

end KSVacuum.Physical.PW
