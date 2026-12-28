import KSVacuum.HopfAssembly
import KSVacuum.SamplingDiagonal

/-!
# Pointwise decoding of a tensor matrix and of a grid diagonal
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Finset
open scoped InnerProductSpace ComplexConjugate
variable {M n N : ℕ} [NeZero M]
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

omit [NeZero M] in
theorem tensor_apply (W : Local β (Label M)) (v : EuclideanSpace ℂ (ι → β))
    (p : ι → Label M) : tensorIso ι W v p =
      ∑ a, v a * ∏ j, W (EuclideanSpace.basisFun β ℂ (a j)) (p j) := by
  change (∑ a, v a • columnVector W a) p = _
  simp [columnVector]

def labels (x : ι → Input M) := fun j => index (x j)
def factor (M : ℕ) (ι : Type) [Fintype ι] := ∏ _ : ι, (weight M:ℂ)⁻¹

abbrev Register (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) :=
  EuclideanSpace ℂ (ι → Label M)

def readGrid (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) [NeZero M] :=
  assembleIso ι (decode M)

theorem readGrid_ae (v : Register ι M) :
    ⇑(readGrid ι M v) =ᵐ[Haar.product (law M) ι]
      fun x => factor M ι * v (labels x) := by
  let b := EuclideanSpace.basisFun (Label M) ℂ
  have e := assemble_ae (decode M) (fun a x => (weight M:ℂ)⁻¹ * b a (index x))
    (fun a => decode_ae (b a)) v
  filter_upwards [e] with x hx
  rw [readGrid,hx,sum_eq_single_of_mem (labels x) (mem_univ _)]
  · rw [mul_comm,prod_mul_distrib]
    have h (j : ι) : b (labels x j) (index (x j)) = 1 := by
      simp [b,labels,EuclideanSpace.basisFun_apply]
    simp only [h,prod_const_one,mul_one,factor]
  intro a _ ha
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  change a j ≠ index (x j) at hj
  rw [prod_eq_zero (mem_univ j) (by
    simp [b,EuclideanSpace.basisFun_apply,hj.symm]),mul_zero]

theorem read_diagonal (z : (ι → Label M) → ℂ) (v : Register ι M) :
    ⇑(readGrid ι M (diagonal z v)) =ᵐ[Haar.product (law M) ι]
      fun x => z (labels x) * readGrid ι M v x := by
  filter_upwards [readGrid_ae (diagonal z v),readGrid_ae v] with x hx h
  rw [hx,h,diagonal_at,mul_left_comm]

theorem read_tensor (W : Local β (Label M)) (v : EuclideanSpace ℂ (ι → β)) :
    readGrid ι M (tensorIso ι W v) = assembleIso ι ((decode M).comp W) v := by
  let b := EuclideanSpace.basisFun β ℂ
  have e := assemble_ae ((decode M).comp W)
    (fun a x => (weight M:ℂ)⁻¹ * W (b a) (index x)) (fun a => decode_ae _) v
  apply Lp.ext
  filter_upwards [readGrid_ae (tensorIso ι W v),e] with x l r
  rw [l,r,tensor_apply,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_mul_distrib,mul_left_comm]
  rfl

end KSVacuum.Quadrature.Hopf
