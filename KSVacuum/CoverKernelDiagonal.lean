import KSVacuum.CoverKernelPeriod

/-!
# The discrepancy of a closed contraction is the sum over nontrivial images
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}

namespace Period
variable (q : Period X I)

/-- Distinct lifts of one periodic label are separated by a period. -/
def Separated (G : Grid X) (P : ℝ) :=
  ∀ x y, q.project y = q.project x → y ≠ x → P ≤ G.d x y

variable [DecidableEq I]

def off (A : X → X → ℝ) (x y : X) :=
  if q.project y = q.project x ∧ y ≠ x then A x y else 0

theorem off_bound (a : Rows G α C A) (s : q.Separated G P) (x : X) :
    Summable (q.off A x) ∧ |∑' y, q.off A x y| ≤ exp (-α*P) * C := by
  apply ((a.total x).scale (exp_pos (-α*P)).le).dominates
  intro y
  unfold off charged
  split
  · next h =>
      rw [← mul_assoc,← exp_add]
      apply le_mul_of_one_le_left (abs_nonneg _)
      exact one_le_exp (by linarith only [mul_le_mul_of_nonneg_left (s x y h.1 h.2) a.rate])
  rw [abs_zero]
  positivity

theorem row_diagonal (a : Rows G α C A) (x : X) :
    q.row A x (q.project x) - A x x = ∑' y, q.off A x y := by
  let m (y : X) := if y = x then A x y else 0
  have e : Summable m := by
    refine ((a.plain x).dominates ?_).1
    intro y
    unfold m
    split
    · exact le_rfl
    rw [abs_zero]
    exact abs_nonneg _
  have t : ∑' y, m y = A x x := by
    rw [tsum_eq_single x (fun y h => by simp [m,h])]
    simp [m]
  rw [row,← t,← (q.masked a x (q.project x)).tsum_sub e]
  refine tsum_congr fun y => ?_
  by_cases h : y = x
  · subst y
    simp [m,off]
  simp [m,off,h]

theorem diagonal (a : Rows G α C A) (i : I) :
    q.matrix A i i - A (q.lift i) (q.lift i) = ∑' y, q.off A (q.lift i) y := by
  simpa only [q.section_eq,matrix_apply] using q.row_diagonal a (q.lift i)

theorem diagonal_bound (a : Rows G α C A) (s : q.Separated G P) (i : I) :
    |q.matrix A i i - A (q.lift i) (q.lift i)| ≤ exp (-α*P) * C := by
  rw [q.diagonal a]
  exact (q.off_bound a s _).2

variable [Fintype I]

theorem product_diagonal (a : Rows G α C A) (b : Rows G α D B) (l : q.Compatible B)
    (i : I) :
    (q.matrix A * q.matrix B) i i - comp A B (q.lift i) (q.lift i) =
      ∑' z, if q.project z = i ∧ z ≠ q.lift i then
          ∑' y, A (q.lift i) y * B y z else 0 := by
  rw [← q.product a b l,q.diagonal (a.product b)]
  simp only [off,q.section_eq,comp]

def fundamental (A : X → X → ℝ) := ∑ i, A (q.lift i) (q.lift i)

theorem trace_bound (a : Rows G α C A) (s : q.Separated G P) :
    |(q.matrix A).trace - q.fundamental A| ≤ Fintype.card I * (exp (-α*P) * C) := by
  simp only [fundamental,Matrix.trace,Matrix.diag_apply,← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => q.diagonal_bound a s i)

theorem product_trace (a : Rows G α C A) (b : Rows G α D B)
    (l : q.Compatible B) (s : q.Separated G P) :
    |(q.matrix A * q.matrix B).trace - q.fundamental (comp A B)| ≤
      Fintype.card I * (exp (-α*P) * (C*D)) := by
  rw [← q.product a b l]
  exact q.trace_bound (a.product b) s

end Period

end KSVacuum.Hessian.Cover
