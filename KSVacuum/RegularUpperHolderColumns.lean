import KSVacuum.RegularUpperHolderLift

/-!
# Partial isometry from orthogonal columns, including zero columns
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

open CircleLog (cx cx_star cx_apply)
variable {A B X : Matrix I I ℝ} {t b : ℝ}


variable {x : I → ℝ}

theorem column_zero (e : star A * A = diagonal x) {j : I} (z : x j = 0) (i : I) :
    A i j = 0 := by
  have s := congrArg (fun P : Matrix I I ℝ => P j j) e
  simp only [star_eq_conjTranspose,Matrix.mul_apply,conjTranspose_apply,star_trivial,
    diagonal_apply_eq,z] at s
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_self_nonneg (A k j))).mp s i (mem_univ i))

def columns (A : Matrix I I ℝ) (x : I → ℝ) :=
  A * diagonal fun i => (√(x i))⁻¹

theorem columns_mul (e : star A * A = diagonal x) (p : ∀ i, 0 ≤ x i) :
    columns A x * diagonal (fun i => √(x i)) = A := by
  ext i j
  rw [columns,mul_diagonal,mul_diagonal]
  rcases (p j).eq_or_lt with u|u
  · rw [column_zero e u.symm,zero_mul,zero_mul]
  rw [mul_assoc,inv_mul_cancel₀ (sqrt_pos.mpr u).ne',mul_one]

theorem columns_contract (e : star A * A = diagonal x) (p : ∀ i, 0 ≤ x i) :
    ‖cx (columns A x)‖ ≤ 1 := by
  let D := diagonal fun i => (√(x i))⁻¹
  have d : star D = D := by simp [D,star_eq_conjTranspose]
  have s : star (columns A x) * columns A x =
      diagonal fun i => (√(x i))⁻¹ * (x i * (√(x i))⁻¹) := by
    change star (A*D) * (A*D) = _
    rw [star_mul,d,Matrix.mul_assoc,← Matrix.mul_assoc (star A) A D,e]
    unfold D
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  apply cx_partial s
  intro i
  rcases (p i).eq_or_lt with u|u
  · simp [← u]
  have h := sqrt_pos.mpr u
  have b : (√(x i))⁻¹ * (x i * (√(x i))⁻¹) = 1 := by
    calc
      _ = (√(x i))⁻¹ * ((√(x i) * √(x i)) * (√(x i))⁻¹) := by
        rw [mul_self_sqrt (p i)]
      _ = 1 := by rw [mul_assoc (√(x i)),mul_inv_cancel₀ h.ne',mul_one,inv_mul_cancel₀ h.ne']
  rw [b,abs_one]

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
