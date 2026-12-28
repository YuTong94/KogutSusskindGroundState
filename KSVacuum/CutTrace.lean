import KSVacuum.TraceWord
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Finite spectral cutoffs and the marked series
-/

noncomputable section
open Filter Topology Real
namespace KSVacuum.Insertion

open Matrix TracePower
open scoped Matrix.Norms.Operator

variable {n : ℕ} (a : ℕ → ℝ) (B W : Entries)

def compress (n : ℕ) (B : Entries) : Mat (Fin n) := of fun i j => B i j

def restrict (n : ℕ) (B : Entries) : Entries :=
  fun i j => if i < n ∧ j < n then B i j else 0

theorem on_cut (i j : Fin n) : restrict n B i j = B i j := ite_eq_left ⟨i.isLt,j.isLt⟩

theorem off_cut (i j : ℕ) (hi : ¬ i < n) : restrict n B i j = 0 :=
  ite_eq_right (fun h => hi h.1)

theorem word_off (l i j : ℕ) (hi : ¬ i < n) :
    word a (restrict n B) (restrict n W) l i j = 0 := by
  cases l with
  | zero => exact off_cut _ _ _ hi
  | succ l => simp only [word,off_cut B i _ hi,zero_mul,tsum_zero]

def weights (n : ℕ) := diagonal (fun i : Fin n => a i)

theorem word_on (l : ℕ) (i j : Fin n) :
    word a (restrict n B) (restrict n W) l i j =
      ((compress n B * weights a n)^l * compress n W) i j := by
  induction l generalizing i with
  | zero => rw [word,on_cut,pow_zero,one_mul]; rfl
  | succ l ih =>
    simp only [word]
    rw [tsum_eq_sum (s := Finset.range n),← Fin.sum_univ_eq_sum_range,pow_succ',
      mul_assoc,Matrix.mul_apply]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih,on_cut,weights,mul_diagonal]
      rfl
    · intro k hk
      rw [word_off _ _ _ _ _ _ (mt Finset.mem_range.mpr hk),mul_zero]

theorem trace_on (n l : ℕ) : marked a (restrict n B) (restrict n W) l =
    trace ((compress n B * weights a n)^l * compress n W * weights a n) := by
  rw [marked,tsum_eq_sum (s := Finset.range n),← Fin.sum_univ_eq_sum_range,trace]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [word_on,diag_apply,weights,mul_diagonal,mul_comm]
  · intro i hi
    rw [word_off _ _ _ _ _ _ (mt Finset.mem_range.mpr hi),mul_zero]

def decay (E : ℕ → ℝ) (δ : ℝ) (i : ℕ) := exp (-δ * E i)
def generator (E : ℕ → ℝ) (n : ℕ) : Mat (Fin n) := diagonal (fun i => -(E i)/2)

theorem flow_generator (E : ℕ → ℝ) (δ : ℝ) (n : ℕ) :
    flow (generator E n) (2*δ) = weights (decay E δ) n := by
  rw [flow,generator,← diagonal_smul,exp_diagonal,weights]
  congr 1
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,decay,Real.exp_eq_exp_ℝ]
  congr 1
  ring

end KSVacuum.Insertion
