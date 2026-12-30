import KSVacuum.WeakGaussianGram

/-!
# Recovering a determinant from an orthogonal sum of two forms
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian.Spatial

open Matrix
open scoped Quaternion

variable {I J : Type} [Fintype I] [Fintype J]

private theorem polarized {A B : Matrix I I ℝ} (a : Aᵀ = A) (b : Bᵀ = B)
    (e : ∀ v, v ⬝ᵥ A *ᵥ v = v ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  have t := e (Pi.single i 1 + Pi.single j 1)
  simp only [mulVec_add,add_dotProduct,dotProduct_add,single_one_dotProduct,
    mulVec_single_one,col_apply] at t
  have u := e (Pi.single i 1)
  have w := e (Pi.single j 1)
  simp only [single_one_dotProduct,mulVec_single_one,col_apply] at u w
  have p : A j i = A i j := congrFun (congrFun a i) j
  have q : B j i = B i j := congrFun (congrFun b i) j
  linarith only [p,q,u,w,t]

theorem det_joint [DecidableEq I] [DecidableEq J] (x : ℝ)
    (D : Matrix I I ℝ) (p : D.PosDef) (A : Matrix (I ⊕ J) (I ⊕ J) ℝ)
    (h : ∀ w, (A *ᵥ w) ⬝ᵥ (A *ᵥ w) =
      (w ∘ Sum.inl) ⬝ᵥ D *ᵥ (w ∘ Sum.inl) + x * ∑ j : J, (w (.inr j))^2) :
    A.det^2 = D.det * x^Fintype.card J := by
  let C := fromBlocks D 0 0 (x • (1 : Matrix J J ℝ))
  have q : Dᵀ = D := by simpa using p.isHermitian.eq
  have l : Cᵀ = C := by
    simp only [C,fromBlocks_transpose,q,transpose_zero,transpose_smul,transpose_one]
  have eq : Aᵀ * A = C := by
    apply polarized (by rw [transpose_mul,transpose_transpose]) l
    intro w
    unfold C
    rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,h,
      fromBlocks_mulVec,zero_mulVec,zero_mulVec,smul_mulVec,one_mulVec,add_zero,zero_add]
    simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Pi.smul_apply,smul_eq_mul,Function.comp_apply,mul_sum,sq]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have f : A.det^2 = C.det := by rw [← eq,det_mul,det_transpose,sq]
  unfold C at f
  rw [f,det_fromBlocks_zero₁₂,det_smul,det_one,mul_one]

end KSVacuum.Weak.Gaussian.Spatial
