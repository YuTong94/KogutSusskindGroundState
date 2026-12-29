import KSVacuum.VarianceRootPolynomial

/-!
# Exact triangular dependence of a retained coefficient on the input orders
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}
variable {V B : Fields I}

theorem portion_congr (s : ℕ) :
    ∀ (r : ℕ) {A B : Fields I}, (∀ i ≤ r, U i = V i) → (∀ i ≤ r, A i = B i) →
      portion U A s r = portion V B s r := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r A B u a
    cases s with
    | zero => rw [seed,seed,a r le_rfl]
    | succ s =>
      funext y
      apply mul_left_cancel₀ (show 2*((s:ℝ)+1) ≠ 0 by positivity)
      rw [step,step,ih s (by omega) r u a]
      congr 1
      apply sum_congr rfl
      intro t ht
      rw [mem_range] at ht
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have e : ∀ j ≤ i, U j = V j := fun j hj => u j (by omega)
      have d : ∀ j ≤ i, A j = B j := fun j hj => a j (by omega)
      have c : ∀ j ≤ r-i, U j = V j := fun j hj => u j (by omega)
      rw [ih t ht i e d,← all_roots U,← all_roots V,ih (s-t) (by omega) (r-i) c c]

theorem part_congr (u : ∀ i ≤ n, U i = V i) (a : ∀ i ≤ n, A i = B i) :
    part U A n = part V B n := by
  funext y
  apply sum_congr rfl
  intro s _
  rw [portion_congr s (n-s) (fun j hj => u j (by omega)) (fun j hj => a j (by omega))]

theorem part_difference (u : ∀ i < n, U i = V i) (a : ∀ i < n, A i = B i) (x : I → ℝ) :
    part U A n x - part V B n x = A n x - B n x := by
  unfold part
  rw [← sum_sub_distrib,sum_eq_single 0]
  · rw [seed,seed,Nat.sub_zero]
  · intro s h hs
    rw [mem_range] at h
    rw [portion_congr s (n-s) (fun j hj => u j (by omega)) (fun j hj => a j (by omega)),sub_self]
  simp

theorem difference_field (u : ∀ i < n, U i = V i) (a : ∀ i < n, A i = B i) :
    part U A n - part V B n = A n - B n :=
  funext (part_difference u a)

end KSVacuum.Perturbed.Variance.Roots
