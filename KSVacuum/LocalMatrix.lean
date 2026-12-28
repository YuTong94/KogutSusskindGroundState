import KSVacuum.SignedPermutations

/-!
# A local matrix as a sum of signed permutations

For entry (i,j), swap i and j, leaving the other registers alone.
A second copy with a minus sign on inputs other than j isolates the
column. This works in any local dimension, including odd dimensions.
-/

noncomputable section
open Finset ContinuousLinearMap
open scoped InnerProductSpace Classical
namespace KSVacuum.LCU

variable {E L R : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype L] [Fintype R]
  (b : OrthonormalBasis (L × R) ℂ E) (a : L → L → ℂ)

abbrev Entry (L : Type) := L × L × Bool

def entryWeight (a : L → L → ℂ) (c : Entry L) := ‖a c.1 c.2.1‖/2

def entryGate (c : Entry L) : E →L[ℂ] E :=
  phase (a c.1 c.2.1) • signed b ((Equiv.swap c.1 c.2.1).prodCongr (Equiv.refl R))
    (fun k => c.2.2 || decide (k.1 = c.2.1))

def matrixOp : E →L[ℂ] E :=
  (b.toBasis.constr ℂ (fun x => ∑ i, a i x.1 • b (i,x.2))).toContinuousLinearMap

theorem matrixOp_apply (j : L) (r : R) :
    matrixOp b a (b (j,r)) = ∑ i, a i j • b (i,r) := by
  simpa only [b.coe_toBasis] using! b.toBasis.constr_basis ℂ
    (fun x => ∑ i, a i x.1 • b (i,x.2)) (j,r)

theorem pair_on_basis (i j k : L) (r : R) :
    ∑ z : Bool, (entryWeight a (i,j,z):ℂ) • entryGate b a (i,j,z) (b (k,r)) =
      if j = k then a i j • b (i,r) else 0 := by
  rw [Fintype.sum_bool]
  simp only [entryGate,entryWeight,smul_apply,signed_apply,Equiv.prodCongr_apply,
    Prod.map_apply,Equiv.refl_apply,Bool.true_or,Bool.false_or,ite_true,decide_eq_true_eq]
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl,Equiv.swap_apply_right,← add_smul,
      smul_smul,← Complex.ofReal_add,add_halves,polar]
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),smul_neg,smul_neg,add_neg_cancel]

theorem entry_sum :
    combine (entryWeight a) (entryGate b a) = matrixOp b a := by
  apply basis_ext b
  rintro ⟨k,r⟩
  rw [matrixOp_apply,combine,sum_apply]
  unfold Entry
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [smul_apply,pair_on_basis]
  simp

theorem entry_mass :
    ∑ c, entryWeight a c = ∑ i, ∑ j, ‖a i j‖ := by
  unfold Entry
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,entryWeight,add_halves]

variable [CompleteSpace E]

def matrixDecomposition : Decomposition (Entry L) (matrixOp b a) where
  w := entryWeight a
  u := entryGate b a
  nonneg c := by unfold entryWeight; positivity
  unit _ := phase_gate _ (signed_unit _ _ _)
  eq := entry_sum b a

theorem entry_bound {B : ℝ} (h : ∀ i j, ‖a i j‖ ≤ B) :
    (matrixDecomposition b a).mass ≤ (Fintype.card L:ℝ)^2*B := by
  rw [Decomposition.mass,matrixDecomposition]
  dsimp only
  rw [entry_mass]
  apply (sum_le_sum (fun i _ => sum_le_sum fun j _ => h i j)).trans_eq
  simp [sq,mul_assoc]

end KSVacuum.LCU
