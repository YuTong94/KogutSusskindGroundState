import KSVacuum.CoverKernelLog

/-!
# Square roots and inverse square roots represented by periodized cover kernels
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {K U : ℝ → X → X → ℝ} {f g : ℝ → ℝ}
variable [DecidableEq I] {q : Period X I}

theorem Period.row_affine (q : Period X I) (h : Rows G α C A) (k : Rows G α D B)
    (a b : ℝ) (x : X) (j : I) :
    q.row (affine A B a b) x j = a * q.row A x j + b * q.row B x j := by
  have u := (q.masked h x j).mul_left a
  have v := (q.masked k x j).mul_left b
  rw [Period.row,Period.row,Period.row,← tsum_mul_left,← tsum_mul_left,← u.tsum_add v]
  apply tsum_congr
  intro y
  by_cases e : q.project y = j <;> simp [affine,e]

theorem Period.Compatible.affine_compatible (l : q.Compatible A) (m : q.Compatible B)
    (h : Rows G α C A) (k : Rows G α D B) (a b : ℝ) :
    q.Compatible (affine A B a b) := by
  intro x j
  rw [q.row_affine h k,q.affine_matrix h k,l x j,m x j]
  rfl

def inverseRoot (K U : ℝ → X → X → ℝ) :=
  affine (integrate K) (integrate U) (2/π) (2/π)

def principal (A : X → X → ℝ) (K U : ℝ → X → X → ℝ) :=
  comp A (inverseRoot K U)

def inverseMass (D : ℝ) := 2/π * D + 2/π * D

variable (v : Resolves q G α D A (fun _ => 1) (fun t => t^2) K)
  (u : Resolves q G α D A (fun t => t^2) (fun _ => 1) U)
  (h : Rows G α C A)
include v u

theorem inverse_root_rows : Rows G α (inverseMass D) (inverseRoot K U) := by
  have l := v.uniform.averaged.affine_rows u.uniform.averaged (2/π) (2/π)
  rw [abs_of_pos (by positivity : (0:ℝ) < 2/π)] at l
  exact l

include h in
theorem principal_rows : Rows G α (C*inverseMass D) (principal A K U) :=
  h.product (inverse_root_rows v u)

variable [Countable X]

theorem inverse_compatible : q.Compatible (inverseRoot K U) :=
  (v.uniform.compatible_integral q v.compatible).affine_compatible
    (u.uniform.compatible_integral q u.compatible) v.uniform.averaged u.uniform.averaged _ _

variable [Fintype I]
open scoped MatrixOrder
include h

theorem inverse_root_matrix (p : (q.matrix A).PosDef) :
    q.matrix (inverseRoot K U) = (CFC.sqrt (q.matrix A))⁻¹ := by
  rw [inverseRoot,q.affine_matrix v.uniform.averaged u.uniform.averaged,
    v.average_matrix h p first_path,u.average_matrix h p second_path,
    root_expansion p,smul_add,first,second]

theorem principal_matrix (p : (q.matrix A).PosDef) :
    q.matrix (principal A K U) = CFC.sqrt (q.matrix A) := by
  rw [principal,q.product h (inverse_root_rows v u) (inverse_compatible v u),
    inverse_root_matrix v u h p]
  exact (root_product p).symm

end KSVacuum.Hessian.Cover
