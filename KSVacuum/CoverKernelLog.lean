import KSVacuum.CoverKernelAverage
import KSVacuum.HessianFunctions

/-!
# A subtracted resolvent formula for the periodic log determinant with its exact cover error
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {K U : ℝ → X → X → ℝ} {f g : ℝ → ℝ}
variable [DecidableEq I] {q : Period X I}

/-- A family of inverse kernels on the cover for the specified pencil. -/
structure Resolves (q : Period X I) (G : Grid X) (α D : ℝ) (A : X → X → ℝ)
    (f g : ℝ → ℝ) (K : ℝ → X → X → ℝ) : Prop where
  uniform : Uniform G α D K
  compatible : ∀ t ∈ Set.Icc (0:ℝ) 1, q.Compatible (K t)
  inverse : ∀ t ∈ Set.Icc (0:ℝ) 1, comp (affine A unit (f t) (g t)) (K t) = unit

def logarithm (A : X → X → ℝ) (K : ℝ → X → X → ℝ) :=
  comp (affine A unit 1 (-1)) (integrate K)

theorem Resolves.log_rows (v : Resolves q G α D A id (fun t => 1-t) K)
    (h : Rows G α C A) : Rows G α ((C+1)*D) (logarithm A K) := by
  have b := h.affine_rows (Rows.unit_rows G h.rate) 1 (-1)
  simp only [abs_one,abs_neg,one_mul] at b
  exact b.product v.uniform.averaged

variable [Fintype I] [Countable X]
open scoped MatrixOrder

theorem Resolves.average_matrix (v : Resolves q G α D A f g K)
    (h : Rows G α C A) (p : (q.matrix A).PosDef) (r : Path f g) :
    q.matrix (integrate K) = p.isHermitian.cfc (average f g) := by
  ext i j
  rw [v.uniform.matrix_integral q,r.entries p]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  exact congrArg (fun M : Mat I => M i j)
    (q.resolvent h (v.uniform.rows t ht) (v.compatible t ht) (v.inverse t ht)).2.symm

theorem Resolves.log_matrix (v : Resolves q G α D A id (fun t => 1-t) K)
    (h : Rows G α C A) (p : (q.matrix A).PosDef) :
    q.matrix (logarithm A K) = cfc log (q.matrix A) := by
  have b := h.affine_rows (Rows.unit_rows G h.rate) 1 (-1)
  rw [logarithm,q.product b v.uniform.averaged
    (v.uniform.compatible_integral q v.compatible),v.average_matrix h p segment,
    q.pencil_matrix h,pencil,one_smul,neg_smul,one_smul,← sub_eq_add_neg,log_product p]

theorem Resolves.log_trace_bound (v : Resolves q G α D A id (fun t => 1-t) K)
    (h : Rows G α C A) (p : (q.matrix A).PosDef) (s : q.Separated G P) :
    |log (q.matrix A).det - q.fundamental (logarithm A K)| ≤
      Fintype.card I * (exp (-α*P) * ((C+1)*D)) := by
  rw [← log_trace p,← v.log_matrix h p]
  exact q.trace_bound (v.log_rows h) s

end KSVacuum.Hessian.Cover
