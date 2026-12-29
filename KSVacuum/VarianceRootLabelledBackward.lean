import KSVacuum.VarianceRootLabelledShift
import KSVacuum.VarianceRootLabelledImplicit

/-!
# Recasting inversion of the free chart as a joint implicit equation
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I A J : Type} [Fintype A] [Fintype J] [DecidableEq J]
    {G : Hessian.Grid I} {c : A → I} {ρ : J → I} {n r s : ℕ}
    {α β B C D L V R : ℝ} {T : (A → ℝ) → (J → ℝ) → ℝ}
variable [Fintype I] (p : 0 < β) (l : β < α)
    (a : Packed G ρ V D s) (u : Packed G c V L s)

def reverseConstraint (F : ((J ⊕ A) → ℝ) → J → ℝ) (z : (J ⊕ (J ⊕ A)) → ℝ) :=
  F (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)) - z ∘ Sum.inr ∘ Sum.inl

omit [DecidableEq J] in
include p l a u in
theorem Positioned.reverseConstraint {F : ((J ⊕ A) → ℝ) → J → ℝ}
    (h : Positioned G (Sum.elim ρ c) ρ α n B 0 F) :
    Positioned G (Sum.elim ρ (Sum.elim ρ c)) ρ β n
      (chainPrice V (D+L) (α-β) B 1 s n + 1) 0 (reverseConstraint F) := by
  let τ := Sum.elim ρ (Sum.elim ρ c)
  have z : Positioned G τ ρ α n 1 0 (fun y => y ∘ Sum.inl) :=
    Positioned.restriction G τ Sum.inl α n
  have y : Positioned G τ c α n 1 0 (fun y => y ∘ Sum.inr ∘ Sum.inr) :=
    Positioned.restriction G τ (Sum.inr ∘ Sum.inr) α n
  have t : Positioned G τ ρ β n 1 0 (fun y => y ∘ Sum.inr ∘ Sum.inl) :=
    Positioned.restriction G τ (Sum.inr ∘ Sum.inl) β n
  let Y := fun x : (J ⊕ (J ⊕ A)) → ℝ => Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr)
  have e : Y 0 = 0 := by funext i; cases i <;> rfl
  have v : Positioned G (Sum.elim ρ c) ρ α n B (Y 0) F := by rw [e]; exact h
  have w : Positioned G τ (Sum.elim ρ c) α n 1 0 Y :=
    (z.both y).enlarge (max_le le_rfl le_rfl)
  exact (v.compose p l (a.both u) zero_le_one w).sub t

omit [Fintype I] in
theorem reverseConstraint_jacobian
    (d : DifferentiableAt ℝ (reverseConstraint (forwardMap R T)) 0) :
    jacobianOn Sum.inl (reverseConstraint (forwardMap R T)) 0 = forwardJac R T 0 := by
  rw [jacobian_slice d]
  change jacD (fun u => chart (averaged R (T 0)) u - 0) 0 = jacD (chart (averaged R (T 0))) 0
  simp only [sub_zero]

omit [Fintype I] in
theorem MorseGerm.reverseConstraint_zero (h : MorseGerm R T) :
    reverseConstraint (forwardMap R T) ∘ graphField (reverseMap R T) =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [h.solves] with y hy
  change (forwardMap R T ∘ substituteFree (reverseMap R T)) y - y ∘ Sum.inl = 0
  exact sub_eq_zero.mpr hy

omit [Fintype I] in
theorem MorseGerm.tangent_unit (h : MorseGerm R T) : (forwardJac R T 0).det ≠ 0 := by
  have d := h.segment.self_of_nhds.2.2 1 (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [blend,sub_self,zero_smul,one_smul,zero_add] using d

end KSVacuum.Perturbed.Variance.Roots
