import KSVacuum.ColoredOperator

/-!
# Positivity for diagonal blocks, congruence, and restriction to real vectors
-/

noncomputable section
open Finset Matrix
namespace KSVacuum.CircleLog
open Uneven.Slab _root_.Unitary
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T : ℕ} {α M a b r : ℝ}
open scoped ComplexOrder

omit [DecidableEq I] in
theorem block_act (A : J → Square I) (x : I × J → ℂ) (i : I) (j : J) :
    (blockDiagonal A *ᵥ x) (i,j) = (A j *ᵥ (fun k => x (k,j))) i := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul]

omit [DecidableEq I] in
theorem block_form (A : J → Square I) (x : I × J → ℂ) :
    star x ⬝ᵥ (blockDiagonal A *ᵥ x) =
      ∑ j, star (fun k => x (k,j)) ⬝ᵥ (A j *ᵥ (fun k => x (k,j))) := by
  simp only [dotProduct,Fintype.sum_prod_type,block_act,Pi.star_apply]
  rw [sum_comm]

omit [DecidableEq I] in
theorem positive_blocks (A : J → Square I) (h : ∀ j, (A j).PosDef) :
    (blockDiagonal A).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
    (isHermitian_blockDiagonal_iff.mpr (fun j => (h j).isHermitian))
  intro x hx
  rw [block_form]
  obtain ⟨⟨i,j⟩,q⟩ := Function.ne_iff.mp hx
  have v : (fun k => x (k,j)) ≠ 0 := fun f => q (congrFun f i)
  exact sum_pos' (fun l _ => (h l).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨j,mem_univ _,(h j).dotProduct_mulVec_pos v⟩

theorem congruence {A B D : Square I} (h : A.PosDef) (u : B * D = 1) :
    (B * A * Bᴴ).PosDef := by
  have k : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_ne_zero_of_right_inverse u))
  exact h.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit k)

theorem real_positive {A : Matrix I I ℝ} (h : (cx A).PosDef) : A.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · have e := h.isHermitian
    change star (cx A) = cx A at e
    rw [← cx_star] at e
    change star A = A
    exact Matrix.ext fun i j => Complex.ofReal_injective (congrArg (fun B => B i j) e)
  intro x hx
  let y := fun i => (x i:ℂ)
  have b : y ≠ 0 := by
    intro z
    apply hx
    funext i
    exact Complex.ofReal_injective (by rw [Pi.zero_apply,Complex.ofReal_zero]; exact congrFun z i)
  have v := h.dotProduct_mulVec_pos b
  rw [← Complex.zero_lt_real]
  simpa [y,dotProduct,mulVec,cx_apply] using v

end KSVacuum.CircleLog
