import KSVacuum.PWCoherent

/-!
# Identifying all coefficients by a finite Fourier table
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Measurement.Fourier Quadrature
variable {n m : ℕ}

abbrev At (n : ℕ) := Fin (n+1)

def table (f : At n → ℂ) (z : ℂ) := ∑ i, f i * z^i.val

theorem extract (f : At n → ℂ) (i : At n) :
    (∑ j : At n, table f (Hopf.root j) * conj (mode 0 j i)) = f i * (n+1:ℂ) := by
  have e (j i : At n) : Hopf.root j ^ i.val = mode 0 j i := (turn_nat _ _).symm
  simp only [table,e,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,orthogonal]
  simp

theorem unique (f g : At n → ℂ) (h : ∀ z, table f z = table g z) (i : At n) : f i = g i := by
  apply mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (n:ℂ)+1 ≠ 0)
  rw [← extract,← extract]
  simp_rw [h]

theorem kernel_unique (f g : At n → At m → ℂ)
    (h : ∀ z w, table (fun i => table (f i) w) (conj z) =
      table (fun i => table (g i) w) (conj z)) (i : At n) (j : At m) : f i j = g i j := by
  apply unique
  intro w
  apply unique (fun i => table (f i) w) (fun i => table (g i) w) _ i
  intro z
  simpa only [starRingEnd_self_apply] using h (conj z) w

def diag (c : ℂ) (i j : At n) : ℂ := if i = j then n.choose i.val * c else 0

theorem diag_table (n : ℕ) (z w c : ℂ) :
    table (fun i : At n => table (diag c i) w) z = (1+z*w)^n * c := by
  simp only [table,diag,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [add_comm 1,add_pow,← Fin.sum_univ_eq_sum_range,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow,one_pow]
  ring

end KSVacuum.Physical.PW
