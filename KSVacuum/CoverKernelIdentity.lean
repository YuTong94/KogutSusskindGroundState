import KSVacuum.CoverKernelDiagonal

/-!
# Identity, powers, and inverse on the quotient
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}

def unit (x y : X) : ℝ := if y = x then 1 else 0

theorem Rows.unit_rows (G : Grid X) (h : 0 ≤ α) : Rows G α 1 unit := by
  refine ⟨h,zero_le_one,fun x => ?_⟩
  have e : charged G α unit x = fun y => if y = x then 1 else 0 := by
    ext y
    by_cases h : y = x
    · subst y
      simp [unit,charged,G.zero]
    simp [unit,charged,h]
  rw [e]
  have v := hasSum_ite_eq x (1 : ℝ)
  exact ⟨fun y => by split <;> simp,v.summable,v.tsum_eq.le⟩

def power (A : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => unit
  | n+1 => comp (power A n) A

theorem Rows.power_rows (a : Rows G α C A) (n : ℕ) : Rows G α (C^n) (power A n) := by
  induction n with
  | zero => rw [power,pow_zero]; exact Rows.unit_rows G a.rate
  | succ n ih => rw [power,pow_succ]; exact ih.product a

namespace Period
variable [DecidableEq I] (q : Period X I)

theorem unit_matrix : q.matrix unit = 1 := by
  ext i j
  rw [matrix_apply,row,tsum_eq_single (q.lift i)]
  · simp only [unit,q.section_eq,ite_true,Matrix.one_apply]
  intro y hy
  simp [unit,hy]

variable [Fintype I]

theorem power_matrix (a : Rows G α C A) (l : q.Compatible A) (n : ℕ) :
    q.matrix (power A n) = (q.matrix A)^n := by
  induction n with
  | zero => rw [power,pow_zero,q.unit_matrix]
  | succ n ih => rw [power,q.product (a.power_rows n) a l,ih,pow_succ]

theorem power_diagonal (a : Rows G α C A) (l : q.Compatible A) (s : q.Separated G P)
    (n : ℕ) (i : I) :
    |((q.matrix A)^n) i i - power A n (q.lift i) (q.lift i)| ≤
      exp (-α*P) * C^n := by
  rw [← q.power_matrix a l]
  exact q.diagonal_bound (a.power_rows n) s i

theorem inverse (a : Rows G α C A) (b : Rows G α D B) (l : q.Compatible B)
    (h : comp A B = unit) :
    (q.matrix A).det ≠ 0 ∧ (q.matrix A)⁻¹ = q.matrix B := by
  have e : q.matrix A * q.matrix B = 1 := by rw [← q.product a b l,h,q.unit_matrix]
  exact ⟨Matrix.det_ne_zero_of_right_inverse e,Matrix.inv_eq_right_inv e⟩

end Period

end KSVacuum.Hessian.Cover
