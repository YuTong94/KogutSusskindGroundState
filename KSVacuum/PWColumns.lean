import KSVacuum.PWExtract

/-!
# Extracting the column index of the symmetric power
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

variable {m n : ℕ}

def column (z : ℂ) (s : At n) (q : GroupQ) :=
  (n.choose s.val:ℂ) * (A q + (-conj (B q))*z)^(n-s.val) * (B q+conj (A q)*z)^s.val

@[fun_prop] theorem continuous_column (z : ℂ) (s : At n) : Continuous (column z s) := by
  unfold column
  fun_prop

theorem columns (n : ℕ) (z t : ℂ) : series (column (n := n) z) t = coherent n z t := by
  funext q
  rw [series,table,coherent,entry,add_comm (A q+_),add_pow,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [column,mul_pow]
  ring

theorem column_zero (h : m < n) (z w : ℂ) (s : At n) (t : At m) :
    bracket (column z s) (column w t) = 0 := by
  apply separate (continuous_column z) (continuous_column w) _ s t
  intro a b
  rw [columns,columns,different h]

theorem column_gram (s t : At n) (z w : ℂ) :
    bracket (column z s) (column w t) = (1+conj z*w)^n * diag (1/((n:ℂ)+1)) s t := by
  have e := separate_eq (n := n) (continuous_column z) (continuous_column w)
    ((1+conj z*w)^n/((n:ℂ)+1)) (by
      intro a b
      rw [columns,columns,gram]
      ring) s t
  rw [e,diag,diag]
  split <;> ring

end KSVacuum.Physical.PW
