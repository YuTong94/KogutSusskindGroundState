import KSVacuum.PWColumns

/-!
# Coefficient formula for the rows in the normalized occupation basis
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Polynomial Quadrature Measurement.Fourier
variable {m n : ℕ}

def form (a b : ℂ) : Polynomial ℂ := C a + C b * X

theorem linear_degree (a b : ℂ) : (form a b).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le (by simp)
  exact natDegree_mul_le.trans (by simp)

def occupation (s : At n) (q : GroupQ) :=
  form (A q) (-conj (B q)) ^ (n-s.val) * form (B q) (conj (A q)) ^ s.val

theorem occupation_degree (s : At n) (q : GroupQ) :
    (occupation s q).natDegree < n+1 := by
  apply Nat.lt_succ_of_le
  apply natDegree_mul_le.trans
  exact (add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (linear_degree _ _)))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (linear_degree _ _)))).trans_eq
    (by simp [Nat.sub_add_cancel (Nat.le_of_lt_succ s.isLt)])

def element (r s : At n) (q : GroupQ) := (n.choose s.val:ℂ) * (occupation s q).coeff r.val

theorem rows (s : At n) (z : ℂ) : series (fun r => element r s) z = column z s := by
  funext q
  have h := eval_eq_sum_range' (occupation_degree s q) z
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [series,table,element,mul_assoc,← mul_sum,← h]
  simp [occupation,form,column,mul_assoc]

theorem integral_formula (r s : At n) (q : GroupQ) :
    element r s q = (∑ j : At n, column (Hopf.root j) s q * conj (mode 0 j r)) / ((n:ℂ)+1) := by
  have e (z : ℂ) : table (fun i => element i s q) z = column z s q :=
    congrFun (rows s z) q
  have h := extract (fun i => element i s q) r
  simp_rw [e] at h
  rw [h,mul_div_cancel_right₀ _ (by exact_mod_cast Nat.succ_ne_zero n : (n:ℂ)+1 ≠ 0)]

@[fun_prop] theorem continuous_element (r s : At n) : Continuous (element r s) := by
  rw [show element r s = fun q =>
    (∑ j : At n, column (Hopf.root j) s q * conj (mode 0 j r)) / ((n:ℂ)+1) from
      funext (integral_formula r s)]
  fun_prop

theorem element_zero (h : m < n) (r s : At n) (u v : At m) :
    bracket (element r s) (element u v) = 0 := by
  apply separate (fun i => continuous_element i s) (fun j => continuous_element j v) _ r u
  intro z w
  rw [rows,rows,column_zero h]

theorem element_gram (r s u v : At n) :
    bracket (element r s) (element u v) = diag (diag (1/((n:ℂ)+1)) s v) r u := by
  apply separate_eq (fun i => continuous_element i s) (fun j => continuous_element j v) _ _ r u
  intro z w
  rw [rows,rows,column_gram]

end KSVacuum.Physical.PW
