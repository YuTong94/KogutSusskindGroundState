import KSVacuum.CoverKernelNear
import KSVacuum.MorsePencil

/-!
# Periodization of the near-identity logarithm without any symmetry assumption
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open MeasureTheory intervalIntegral
open scoped ContDiff
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {t : ℝ}

variable [DecidableEq I] [Fintype I] {q : Period X I}
variable (a : Rows G α C A) (h : C < 1) (j : q.Compatible A)


namespace Rows
include a h j

theorem near_inverse (v : t ∈ Set.Icc (0:ℝ) 1) :
    (pencil (q.matrix A) t 1).det ≠ 0 ∧
      (pencil (q.matrix A) t 1)⁻¹ = q.matrix (neumann A t) :=
  q.resolvent a (a.neumann_rows h t v) ((a.near h j).compatible t v) (a.neumann_right h v)

theorem near_regular : Regular (fun t => (pencil (q.matrix A) t 1)⁻¹) := by
  intro i k
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  have s (u v : I) : ContDiffAt ℝ ∞ (fun t => pencil (q.matrix A) t 1 u v) t := by
    simp only [pencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  exact (inverse_entry_smooth s (a.near_inverse h j ht).1 i k).continuousAt.continuousWithinAt

variable [Countable X]

theorem near_integral :
    q.matrix (integrate (neumann A)) = Hessian.integral (fun t => (pencil (q.matrix A) t 1)⁻¹) := by
  ext i k
  rw [(a.near h j).uniform.matrix_integral q,Hessian.integral,Matrix.of_apply]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact fun t ht => congrArg (fun M : Mat I => M i k) (a.near_inverse h j ht).2.symm

theorem correction_matrix :
    q.matrix (correction A) =
      Hessian.integral (fun t => (pencil (q.matrix A) t 1)⁻¹ * q.matrix A) := by
  rw [correction,q.product (a.near h j).uniform.averaged a j,a.near_integral h j]
  ext i k
  have m (u : I) (_ : u ∈ (univ : Finset I)) :
      IntervalIntegrable (fun t => (pencil (q.matrix A) t 1)⁻¹ i u * q.matrix A u k)
        volume 0 1 := (a.near_regular h j i u).intervalIntegrable.mul_const _
  simp only [Hessian.integral,Matrix.of_apply,Matrix.mul_apply,intervalIntegral.integral_finsetSum m,
    intervalIntegral.integral_mul_const]

end Rows

end KSVacuum.Hessian.Cover
