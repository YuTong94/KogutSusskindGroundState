import KSVacuum.PWRows

/-!
# Peter–Weyl functions and their exact probability-Haar normalization
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

variable {m n : ℕ}

def factor (r s : At n) : ℝ :=
  Real.sqrt (((n:ℝ)+1)/(n.choose r.val * (n.choose s.val:ℝ)))

def psi (r s : At n) (q : GroupQ) : ℂ := factor r s * element r s q

@[fun_prop] theorem continuous_psi (r s : At n) : Continuous (psi r s) :=
  continuous_const.mul (continuous_element r s)

theorem choose_pos (r : At n) : 0 < (n.choose r.val:ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ r.isLt))

theorem formula (r s : At n) (q : GroupQ) :
    psi r s q =
      (Real.sqrt (((n:ℝ)+1)*n.choose s.val/n.choose r.val):ℂ) * (occupation s q).coeff r.val := by
  have a := choose_pos r
  have b := choose_pos s
  have k : factor r s * n.choose s.val =
      Real.sqrt (((n:ℝ)+1)*n.choose s.val/n.choose r.val) := by
    unfold factor
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  rw [psi,element,← mul_assoc,← k,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem norm_factor (r s : At n) :
    (factor r s:ℂ)^2 * (n.choose r.val * (n.choose s.val * (1/((n:ℂ)+1)))) = 1 := by
  have a := choose_pos r
  have b := choose_pos s
  have h : factor r s ^ 2 * (n.choose r.val * (n.choose s.val * (1/((n:ℝ)+1)))) = 1 := by
    rw [factor,Real.sq_sqrt (by positivity)]
    field_simp
  have e := congrArg Complex.ofReal h
  push_cast at e
  exact e

theorem psi_zero (h : m < n) (r s : At n) (u v : At m) :
    bracket (psi r s) (psi u v) = 0 := by
  unfold psi
  rw [bracket_scale,element_zero h,mul_zero]

theorem psi_gram (r s u v : At n) :
    bracket (psi r s) (psi u v) = if r = u ∧ s = v then 1 else 0 := by
  unfold psi
  rw [bracket_scale,element_gram,Complex.conj_ofReal,diag,diag]
  by_cases k : r = u
  · subst u
    by_cases z : s = v
    · subst v
      simp only [ite_true,and_self,← sq]
      exact norm_factor _ _
    simp [z]
  simp [k]

end KSVacuum.Physical.PW
