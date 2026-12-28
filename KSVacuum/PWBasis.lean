import KSVacuum.PWMonomial
import KSVacuum.PWFiltration

/-!
# The full one-link polynomial cutoff is spanned by the occupation basis
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Module Tensor
variable {n : ℕ}

def function (x : Label n) : Functions₁ := ⟨psi x.2.1 x.2.2,continuous_psi _ _⟩

theorem function_mem (x : Label n) : function x ∈ polys n :=
  ((psi_mem x.2.1 x.2.2).mono (Nat.le_of_lt_succ x.1.isLt)).representative _

def vector (x : Label n) : subspace n := ⟨toWave (function x),function x,function_mem x,rfl⟩

theorem gram_link (x y : Label n) :
    ⟪vector x,vector y⟫_ℂ = bracket (function x) (function y) := by
  change ⟪toWave (function x),toWave (function y)⟫_ℂ = _
  rw [L2.inner_def,bracket]
  have h (i : Label n) : ⇑(toWave (function i)) =ᵐ[probability] function i :=
    ContinuousMap.coeFn_toLp _ _
  apply integral_congr_ae
  filter_upwards [h x,h y] with q hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm]

theorem ortho (n : ℕ) : Orthonormal ℂ (vector (n := n)) := by
  classical
  apply orthonormal_iff_ite.mpr
  rintro ⟨i,r,s⟩ ⟨j,u,v⟩
  rw [gram_link]
  change bracket (psi r s) (psi u v) = _
  rcases lt_trichotomy i.val j.val with l | e | h
  · rw [bracket_flip,psi_zero l,map_zero,ite_eq_right]
    intro he
    exact l.ne (congrArg (fun x : Label n => x.1.val) he)
  · have k := Fin.ext e
    subst j
    rw [psi_gram]
    simp
  · rw [psi_zero h,ite_eq_right]
    intro he
    exact h.ne' (congrArg (fun x : Label n => x.1.val) he)

theorem dimension (n : ℕ) : Fintype.card (Label n) = finrank ℂ (subspace n) :=
  le_antisymm (ortho n).linearIndependent.fintype_card_le_finrank (rank_upper n)

theorem complete (n : ℕ) : Submodule.span ℂ (Set.range (vector (n := n))) = ⊤ :=
  (ortho n).linearIndependent.span_eq_top_of_card_eq_finrank' (dimension n)

def basis (n : ℕ) : OrthonormalBasis (Label n) ℂ (subspace n) :=
  OrthonormalBasis.mk (ortho n) (complete n).ge

theorem basis_apply (x : Label n) : basis n x = vector x :=
  congrFun (OrthonormalBasis.coe_mk _ _) _

theorem cubic (n : ℕ) : finrank ℂ (subspace n) ≤ (n+1)^3 := by
  rw [← dimension,label_count]
  calc
    _ ≤ ∑ _q ∈ range (n+1), (n+1)^2 :=
      sum_le_sum fun q hq => Nat.pow_le_pow_left (mem_range.mp hq) _
    _ = _ := by simp [show (n+1)^3 = (n+1)*(n+1)^2 by ring]

end KSVacuum.Physical.PW
