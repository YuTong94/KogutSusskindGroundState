import KSVacuum.PWRelabel

/-!
# Local realization of the scheduled tree-gauge embedding
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}
open scoped Classical
open Test Poly

def finish (hn : 0 < N) (a : m ≤ k) (b : n ≤ k) :
    Register (Labels N m n) →ₗᵢ[ℂ] band hn .full k :=
  (fullBasis hn k).repr.symm.toLinearIsometry.comp
    (relabel (combine a b) (combine_injective a b))

theorem finish_basis (hn : 0 < N) (a : m ≤ k) (b : n ≤ k) (i : Labels N m n) :
    finish hn a b (EuclideanSpace.basisFun _ ℂ i) = state hn (combine a b i) := by
  change (fullBasis hn k).repr.symm (relabel _ _ _) = _
  rw [relabel_basis,EuclideanSpace.basisFun_apply,OrthonormalBasis.repr_symm_single,fullBasis_apply]

theorem finish_wave (hn : 0 < N) (a : m ≤ k) (b : n ≤ k) (x : Register (Labels N m n)) :
    (finish hn a b x).val = wave N (∑ i, x i • Tensor.psi (combine a b i)) := by
  nth_rw 1 [← synthesis x]
  rw [map_sum,Submodule.coe_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,finish_basis,map_smul,Submodule.coe_smul_of_tower]
  rfl

def localTree (hn : 0 < N) (h : padding N n ≤ k) :
    Register (ResidualIndex N n) →ₗᵢ[ℂ] band hn .full k :=
  (finish hn ((plan_width hn n).trans h) ((padding_ge N n).trans h)).comp
    ((run n (plan hn) 0).comp (startRegister N n))

theorem start_basis (i : ResidualIndex N n) :
    startRegister N n (EuclideanSpace.basisFun _ ℂ i) =
      EuclideanSpace.basisFun _ ℂ (initialLabels i) :=
  relabel_basis initialLabels (fun _ _ e => congrArg Prod.snd e) _

theorem local_tree_basis (hn : 0 < N) (h : padding N n ≤ k) (i : ResidualIndex N n) :
    localTree hn h (EuclideanSpace.basisFun _ ℂ i) = treeState hn h i := by
  apply Subtype.ext
  change (finish hn ((plan_width hn n).trans h) ((padding_ge N n).trans h)
    (run n (plan hn) 0 (startRegister N n (EuclideanSpace.basisFun _ ℂ i)))).val =
      wave N (undoTree hn i)
  rw [finish_wave,start_basis]
  apply congrArg (wave N)
  ext1 U
  simp only [sum_apply,smul_apply,smul_eq_mul,combine_value,undo_eval]
  have e := run_value (fun a => U a.val) (fun e => U e.val) (plan hn)
    (EuclideanSpace.basisFun _ ℂ (initialLabels i))
  rw [plan_eval,realize_basis,initial_value] at e
  exact e

theorem local_tree (hn : 0 < N) (h : padding N n ≤ k) :
    localTree hn h = treeIsometry hn h := by
  ext1 x
  nth_rw 1 [← synthesis x]
  rw [map_sum]
  simp only [map_smul,local_tree_basis]
  rfl

theorem scheduled_tree {S : ℕ} (hn : 0 < N) (hS : 2 ≤ S) (hN : N ≤ S) :
    scheduledTree hn hS hN =
      localTree hn (enough_padding hS hN) ∧
    (plan hn).length ≤ 4*N*(N^2+1) ∧
    width (2*S^140) (plan hn) 0 ≤ Ramp.twiceSpin S :=
  ⟨(local_tree _ _).symm,plan_length hn,(plan_width hn _).trans (enough_padding hS hN)⟩

end KSVacuum.Physical.PW
