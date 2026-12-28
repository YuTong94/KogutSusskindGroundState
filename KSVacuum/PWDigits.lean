import KSVacuum.PWTree
import KSVacuum.TreeWaves
import KSVacuum.HopfAssembly

/-!
# From arbitrary converted digit registers to the tree pullback by local steps
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}
open Quadrature.Hopf Poly Test
open scoped Classical
variable {β : Type} [Fintype β] (F : Register β →ₗᵢ[ℂ] subspace n)

def encoding : Quadrature.Hopf.Local β (Idx n) :=
  (Tensor.basis n).repr.toLinearIsometry.comp F

def readDigit (a : β) : Functions₁ :=
  ∑ i, encoding F (EuclideanSpace.basisFun β ℂ a) i • phi i

theorem digit_wave (a : β) :
    toWave (readDigit F a) = convert F (EuclideanSpace.basisFun β ℂ a) := by
  rw [readDigit,map_sum]
  simp_rw [map_smul,phi_wave]
  exact (Submodule.coe_sum _ _ _).symm.trans
    (congrArg Subtype.val ((Tensor.basis n).sum_repr _))

theorem column_function (hn : 0 < N) (x : Free N → β) :
    (∏ e, substitute (residual hn e) (readDigit F (x e))) =
    ∑ i, columnVector (encoding F) x i • undoTree hn i := by
  ext1 U
  rw [prod_apply]
  have e (a : Free N) : substitute (residual hn a) (readDigit F (x a)) U =
      readDigit F (x a) (Haar.fix hn U a) :=
    congrArg (readDigit F (x a)) (residual_eval hn a U)
  simp_rw [e]
  simp only [readDigit,sum_apply,smul_apply,smul_eq_mul,Fintype.prod_sum,undo_eval,
    prod_mul_distrib,columnVector,WithLp.ofLp_toLp]

theorem column_wave (hn : 0 < N) (h : padding N n ≤ k) (x : Free N → β) :
    (localTree hn h (columnVector (encoding F) x)).val =
      unfix hn (Tensor.column (fun _ => convert F) x) := by
  rw [local_tree]
  change (∑ i, columnVector (encoding F) x i • treeState hn h i : band hn .full k).val = _
  rw [Submodule.coe_sum,Tensor.column]
  simp_rw [← digit_wave]
  rw [unfix_wave,column_function,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,Submodule.coe_smul_of_tower]
  rfl

theorem tree_output (hn : 0 < N) (h : padding N n ≤ k) (x : Register (Free N → β)) :
    localTree hn h (tensorIso (Free N) (encoding F) x) = treeOutput hn h F x := by
  apply Subtype.ext
  change (localTree hn h (∑ a, x a • columnVector (encoding F) a)).val =
    unfix hn (∑ a, x a • Tensor.column (fun _ => convert F) a)
  rw [map_sum,map_sum,Submodule.coe_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul,map_smul,Submodule.coe_smul_of_tower,column_wave]

end KSVacuum.Physical.PW
