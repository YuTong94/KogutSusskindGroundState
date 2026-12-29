import KSVacuum.CoverKernelJacobi
import KSVacuum.CoverKernelOperational

/-!
# A combined diagonal logarithm before the periodic trace is closed
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Perturbed.Variance.Roots
open scoped MatrixOrder
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}

def total (L A : X → X → ℝ) := affine L (correction A) (1/2) 1

def totalCost (D C : ℝ) := (1/2)*D + (1-C)⁻¹*C

theorem total_rows (b : Rows G α D B) (a : Rows G α C A) (h : C < 1) :
    Rows G α (totalCost D C) (total B A) := by
  simpa only [total,totalCost,abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_one,one_mul] using
    b.affine_rows (a.correction_rows h) (1/2) 1

variable [Countable X] [Fintype I] [DecidableEq I] {q : Period X I}
variable {Q N : Mat I}

theorem correction_compatible (a : Rows G α C A) (h : C < 1) (j : q.Compatible A) :
    q.Compatible (correction A) := by
  have v := a.near h j
  exact Period.Compatible.product v.uniform.averaged a
    (v.uniform.compatible_integral q v.compatible) j

omit [Countable X] in
theorem root_nonsingular (p : Q.PosDef) : (CFC.sqrt Q).det ≠ 0 := by
  intro e
  have t := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self Q p.posSemidef.nonneg)
  rw [Matrix.det_mul,e,zero_mul] at t
  exact p.det_pos.ne' t.symm

theorem total_entry (b : Rows G α D B) (a : Rows G α C A) (h : C < 1)
    (j : q.Compatible A) (l : q.matrix B = cfc log Q) (p : Q.PosDef)
    (e : N - CFC.sqrt Q = CFC.sqrt Q * q.matrix A) (i : I) :
    q.matrix (total B A) i i = diagonalLog Q N i := by
  rw [total,q.affine_matrix b (a.correction_rows h),l,
    a.jacobi_matrix h j (root_nonsingular p) e,one_smul]
  rfl

theorem total_trace (b : Rows G α D B) (a : Rows G α C A) (h : C < 1)
    (j : q.Compatible A) (l : q.matrix B = cfc log Q) (p : Q.PosDef)
    (e : N - CFC.sqrt Q = CFC.sqrt Q * q.matrix A) (s : q.Separated G P) :
    |log |N.det| - q.fundamental (total B A)| ≤
      Fintype.card I * (exp (-α*P)*totalCost D C) := by
  have u : (q.matrix (total B A)).trace = log |N.det| := by
    rw [← diagonal_sum p (a.near_segment h j (root_nonsingular p) e)]
    exact sum_congr rfl fun i _ => total_entry b a h j l p e i
  rw [← u]
  exact q.trace_bound (total_rows b a h) s

end KSVacuum.Hessian.Cover
