import KSVacuum.PWCharacter
import KSVacuum.PWWeights
import KSVacuum.PolynomialWords

/-!
# Reality and a geometric majorant at physical time twenty
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real
variable {n N m : ℕ}

theorem character_rev (z : GroupQ) (i : At n) :
    character i.rev z = conj (character i z) := by
  rw [character,character,map_mul,map_pow,map_pow,starRingEnd_self_apply,Fin.val_rev,
    show n+1-(i.val+1) = n-i.val by omega,show n-(n-i.val) = i.val by omega,mul_comm]

theorem trace_real (n : ℕ) (p : GroupQ) : conj (trace n p) = trace n p := by
  obtain ⟨u,z,h,rfl⟩ := diagonalize p
  rw [trace_comm n (u*z),← mul_assoc,inv_mul_cancel,one_mul]
  simp only [trace,diag_spin z h,ite_true,map_sum]
  exact (sum_congr rfl (fun i _ => (character_rev z i).symm)).trans
    (Equiv.sum_comp Fin.revPerm (fun i : At n => character i z))

theorem shell_real (n : ℕ) (p q : GroupQ) : ((shell n p q).re:ℂ) = shell n p q := by
  apply Complex.conj_eq_iff_re.mp
  rw [shell_eq,map_mul,trace_real,map_add,map_natCast,map_one]

def decay20 (n : ℕ) := exp (-20 * (Test.weight n/2))

def heatAtom (p q : GroupQ) (n : ℕ) := decay20 n * (shell n p q).re

theorem heat_zero (p q : GroupQ) : heatAtom p q 0 = 1 := by
  simp [heatAtom,shell_zero,decay20,Test.weight]

theorem decay_bound (n : ℕ) : decay20 n ≤ (1/16:ℝ)^n := by
  have h : (16:ℝ) ≤ exp (15/2) := by
    rw [show (15:ℝ)/2 = 15/4+15/4 by norm_num,exp_add]
    nlinarith only [add_one_le_exp (15/4)]
  calc
    _ ≤ exp ((n:ℝ)*(-(15/2))) := exp_le_exp.mpr (by
      unfold Test.weight
      by_cases e : n = 0
      · simp [e]
      have a : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
      nlinarith)
    _ ≤ _ := by
      rw [exp_natCast_mul,exp_neg,one_div]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h) n

theorem nat_succ_exp (n : ℕ) : (n:ℝ)+1 ≤ 2^n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n))

theorem heat_atom_bound (p q : GroupQ) (n : ℕ) :
    |heatAtom p q n| ≤ (1/4:ℝ)^n := by
  rw [heatAtom,abs_mul,abs_of_nonneg (show 0 ≤ decay20 n by unfold decay20; positivity)]
  have h := (Complex.abs_re_le_norm (shell n p q)).trans (shell_bound n p q)
  apply (mul_le_mul (decay_bound n)
    (h.trans (pow_le_pow_left₀ (by positivity) (nat_succ_exp n) 2))
    (abs_nonneg _) (by positivity)).trans_eq
  rw [pow_right_comm,← mul_pow]
  norm_num

end KSVacuum.Physical.PW
