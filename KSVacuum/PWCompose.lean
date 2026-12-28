import KSVacuum.PWNormalized

/-!
# The symmetric-power composition law from the two-variable polynomial
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

variable {n : ℕ}

theorem choose_ne (s : At n) : (n.choose s.val:ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ s.isLt)).ne'

theorem pair_entry (p q : GroupQ) (z w : ℂ) :
    entry z (conj w) (p*q⁻¹) =
    (B p + conj (A p)*z) * conj (B q + conj (A q)*w) +
    (A p + (-conj (B p))*z) * conj (A q + (-conj (B q))*w) := by
  simp only [entry,A_mul,B_mul,A_inv,B_inv,map_add,map_sub,map_neg,map_mul,
    starRingEnd_self_apply]
  ring

theorem pair_columns (n : ℕ) (p q : GroupQ) (z w : ℂ) :
    coherent n z (conj w) (p*q⁻¹) =
    ∑ s : At n, column z s p * conj (column w s q) / (n.choose s.val:ℂ) := by
  rw [coherent,pair_entry,add_pow,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [column,map_mul,map_pow,map_natCast,mul_pow]
  have h := choose_ne i
  field_simp

theorem elements (n : ℕ) (p : GroupQ) (z t : ℂ) :
    table (fun i : At n => table (fun j : At n => element i j p) t) z =
    coherent n z t p := by
  rw [← columns,series]
  conv_rhs => unfold table; arg 2; ext j; dsimp only; rw [← rows]
  simp only [series,table,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem weighted_table (n : ℕ) (p q : GroupQ) (z w : ℂ) :
    table (fun i : At n => table (fun j : At n =>
      ∑ s : At n, element i s p * conj (element j s q) / (n.choose s.val:ℂ)) (conj w)) z =
      coherent n z (conj w) (p*q⁻¹) := by
  rw [pair_columns]
  conv_rhs =>
    arg 2
    ext s
    rw [← rows,← rows]
  simp only [series,table,sum_mul,map_sum,map_mul,map_pow,mul_sum,sum_div]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem weighted_product (r t : At n) (p q : GroupQ) :
    (∑ s : At n, element r s p * conj (element t s q) / (n.choose s.val:ℂ)) =
    element r t (p*q⁻¹) := by
  apply kernel_unique (fun i j => ∑ s : At n,
    element i s p * conj (element j s q) / (n.choose s.val:ℂ))
    (fun i j => element i j (p*q⁻¹)) _ r t
  intro z w
  simpa only [starRingEnd_self_apply,elements] using weighted_table n p q (conj z) (conj w)

end KSVacuum.Physical.PW
