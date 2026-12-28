import KSVacuum.PWTerm
import KSVacuum.PWRows

/-!
# A bounded five-index expansion, with no division by a matrix entry
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Polynomial

theorem form_coeff (x y : ℂ) (n i : ℕ) :
    (form x y ^ n).coeff i = (n.choose i:ℂ)*x^(n-i)*y^i := by
  rw [form,add_comm,add_pow,finsetSum_coeff]
  have e (j : ℕ) :
      ((C y * X)^j * C x^(n-j) * (n.choose j:Polynomial ℂ)).coeff i =
      if i = j then (n.choose j:ℂ)*x^(n-j)*y^j else 0 := by
    rw [← coeff_C_mul_X_pow]
    congr 1
    simp only [map_mul,map_pow,map_natCast,mul_pow]
    ring
  simp_rw [e]
  simp only [sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i h
    rw [Nat.choose_eq_zero_of_lt (by omega : n < i),Nat.cast_zero,zero_mul,zero_mul]

namespace Term

def bin (x y : Term) (k j : ℕ) : Term :=
  ((x.power (k-j)).times (y.power j)).scale (k.choose j)

theorem bin_val (x y : Term) (k j : ℕ) (q : GroupQ) :
    (bin x y k j).val q = (k.choose j:ℂ) * x.val q^(k-j) * y.val q^j := by
  rw [bin,scale_val,times_val,power_val,power_val,mul_assoc]

theorem bin_sum {k n : ℕ} (h : k ≤ n) (x y : Term) (q : GroupQ) :
    (∑ j : At n, (bin x y k j.val).val q) = (x.val q + y.val q)^k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (bin x y k j).val q),
    ← sum_range_add_sum_Ico _ (Nat.succ_le_succ h)]
  have e : ∑ j ∈ Ico (k+1) (n+1), (bin x y k j).val q = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [bin_val,Nat.choose_eq_zero_of_lt (mem_Ico.mp hj).1,Nat.cast_zero,zero_mul,zero_mul]
  rw [e,add_zero,add_comm (x.val q),add_pow]
  exact sum_congr rfl fun i _ => by rw [bin_val]; ring

def choice (x y u v : Term) (k i : ℕ) (j l : ℕ) :=
  ((bin x y (k-i) j).times (bin u v i l)).scale (k.choose i)

theorem choice_val {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n)
    (x y u v : Term) (q : GroupQ) :
    (∑ p : At n × At n, (choice x y u v k i p.1.val p.2.val).val q) =
    (form (x.val q + y.val q) (u.val q + v.val q) ^ k).coeff i := by
  rw [Fintype.sum_prod_type,form_coeff]
  simp only [choice,scale_val,times_val,← mul_sum,bin_sum hi,← sum_mul,
    bin_sum ((Nat.sub_le k i).trans hk),mul_assoc]

end Term

end KSVacuum.Physical.PW
