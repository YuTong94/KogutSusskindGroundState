import KSVacuum.RegularUpperHolderColumns
import KSVacuum.RegularUpperPressureSpectrum

/-!
# Singular-value factors with trace normalization
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

open CircleLog (cx cx_star cx_apply)
variable {A B X : Matrix I I ℝ} {t b : ℝ}

theorem positive_basis (h : A.PosSemidef) :
    ∃ U : unitary (Matrix I I ℝ), ∃ x : I → ℝ,
      (∀ i, 0 ≤ x i) ∧ A = U.val * diagonal x * star U.val ∧
      ∀ m : ℕ, (A^m).trace = ∑ i, x i ^ m := by
  refine ⟨h.isHermitian.eigenvectorUnitary,h.isHermitian.eigenvalues,
    h.eigenvalues_nonneg,?_,MicroSlice.trace_power h.isHermitian⟩
  have d := h.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at d
  exact d

theorem rotate_diagonal (U : unitary (Matrix I I ℝ)) (D : Matrix I I ℝ) :
    star U.val * (U.val * D * star U.val) * U.val = D := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Unitary.coe_star_mul_self,
    one_mul,Matrix.mul_assoc,Unitary.coe_star_mul_self,mul_one]

theorem singular_basis (X : Matrix I I ℝ) :
    ∃ (A B : Matrix I I ℝ) (s : I → ℝ), (∀ i, 0 ≤ s i) ∧
      ‖cx A‖ ≤ 1 ∧ ‖cx B‖ ≤ 1 ∧ X = A * diagonal s * B ∧
      ∀ m : ℕ, ((star X*X)^m).trace = ∑ i, s i ^ (2*m) := by
  have h : (star X*X).PosSemidef := posSemidef_conjTranspose_mul_self X
  obtain ⟨U,x,p,d,g⟩ := positive_basis h
  have e : star (X*U.val) * (X*U.val) = diagonal x := by
    calc
      _ = star U.val * (star X*X) * U.val := by simp only [star_mul,Matrix.mul_assoc]
      _ = _ := by rw [d,rotate_diagonal]
  refine ⟨columns (X*U.val) x,star U.val,fun i => √(x i),fun _ => sqrt_nonneg _,
    columns_contract e p,cx_orthogonal ?_,?_,?_⟩
  · rw [star_star,Unitary.mul_star_self_of_mem U.prop]
  · rw [columns_mul e p,Matrix.mul_assoc,Unitary.mul_star_self_of_mem U.prop,mul_one]
  intro m
  rw [g]
  exact sum_congr rfl fun i _ => by rw [pow_mul,sq_sqrt (p i)]

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
