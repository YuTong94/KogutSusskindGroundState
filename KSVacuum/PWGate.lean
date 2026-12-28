import KSVacuum.PWControls

/-!
# Pointwise correctness of the sparse two-link matrix
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}

abbrev Pair (m n : ℕ) := Idx m × Idx n
def pairValue (i : Pair m n) (u v : GroupQ) := phi i.1 u * phi i.2 v

def gate (b : Bool) (z : Pair (m+n) n) (i : Pair m n) :=
  ∑ t : At i.2.1.val,
    if targetLabel b i.2 t = z.2 then controlEntry b i.1 i.2 t z.1 else 0

theorem gate_zero (b : Bool) (z : Pair (m+n) n) (i : Pair m n) (h : z.2.1 ≠ i.2.1) :
    gate b z i = 0 := by
  refine sum_eq_zero fun t _ => ite_eq_right fun e => ?_
  exact h ((congrArg Sigma.fst e).symm.trans (by cases b <;> rfl))

theorem gate_value (b : Bool) (i : Pair m n) (u v : GroupQ) :
    (∑ z : Pair (m+n) n, gate b z i * pairValue z u v) = pairValue i u (shear b u v) := by
  rw [Fintype.sum_prod_type]
  simp only [gate,pairValue,sum_mul,ite_mul,zero_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,← mul_assoc,← sum_mul,control_expand]
  rw [shear_phi,mul_sum]
  exact sum_congr rfl fun t _ => mul_assoc _ _ _

theorem gate_sizes (m n : ℕ) :
    Fintype.card (Pair m n) ≤ (m+1)^3*(n+1)^3 ∧
    Fintype.card (Pair (m+n) n) ≤ (m+n+1)^3*(n+1)^3 := by
  simp only [Pair,Fintype.card_prod]
  exact ⟨Nat.mul_le_mul (size_cubic _) (size_cubic _),
    Nat.mul_le_mul (size_cubic _) (size_cubic _)⟩

end KSVacuum.Physical.PW
