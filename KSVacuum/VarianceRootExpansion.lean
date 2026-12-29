import KSVacuum.VarianceRootCode

/-!
# An explicit dimension-independent tree expansion of every rooted coefficient
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}

def program : (s r : ℕ) → Code s r
  | 0,r => Code.vertex r
  | s+1,r =>
    let products : Code (s+1) r := Code.combine fun b : Fin (s+1) =>
      Code.combine fun a : Fin (r+1) =>
        ((program b.val a.val).attach (program (s-b.val) (r-a.val))).relabel
          (by omega) (by omega)
    ((program s r).close.add (products.scale (-1))).scale (2*((s:ℝ)+1))⁻¹
termination_by s _ => s
decreasing_by all_goals omega

theorem program_value (h : Data p U) (s : ℕ) :
    ∀ (r : ℕ) (A : Fields I), Data p A → (program s r).value U A = portion U A s r := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r A q
    cases s with
    | zero => rw [program,Code.vertex_value,seed]
    | succ s =>
      funext x
      apply mul_left_cancel₀ (show 2*((s:ℝ)+1) ≠ 0 by positivity)
      rw [step,program,Code.scale_value,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,
        Code.add_value,Code.scale_value,neg_one_mul,← sub_eq_add_neg,Code.close_value h q,
        ih s (by omega) r A q,Code.combine_value,← Fin.sum_univ_eq_sum_range]
      congr 1
      apply sum_congr rfl
      intro b _
      rw [Code.combine_value,← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro a _
      rw [Code.relabel_value,Code.attach_value h q,ih b.val b.isLt a.val A q,
        ih (s-b.val) (by omega) (r-a.val) U h,all_roots]

theorem monomials (h : Data p U) (q : Data p A) (s r : ℕ) (x : I → ℝ) :
    portion U A s r x = ∑ i, (program s r).weight i *
      ((program s r).term i).evaluate U A x := by
  rw [← program_value h s r A q]
  rfl

theorem coefficient_monomials (h : Data p U) (q : Data p A) (n : ℕ) (x : I → ℝ) :
    part U A n x = ∑ s ∈ range (n+1), ∑ i, (program s (n-s)).weight i *
      ((program s (n-s)).term i).evaluate U A x := by
  exact sum_congr rfl fun s _ => monomials h q s (n-s) x

theorem coefficient_budget (hs : s ≤ n) (i : (program s (n-s)).indices) {j k : ℕ}
    (hj : j ∈ ((program s (n-s)).term i).orders) (hk : k + 2*(n+1) ≤ 10) :
    let t := (program s (n-s)).term i
    n+1 = t.orders.sum + t.laps ∧ t.slots = 2*s ∧
    t.slots ≤ 2*(n+1-j) ∧ k + t.slots ≤ 10-2*j ∧ k + t.slots + 2 ≤ 10 := by
  let t := (program s (n-s)).term i
  have d := t.derivative_budget hj (k := k) (by omega)
  rw [Nat.sub_add_cancel hs] at d
  exact ⟨by simpa only [Nat.sub_add_cancel hs] using t.order.1,t.counts.2.2.2,d⟩

theorem same_input_order (hs : s ≤ n) (i : (program s (n-s)).indices)
    (hj : n+1 ∈ ((program s (n-s)).term i).orders) :
    let t := (program s (n-s)).term i
    s = 0 ∧ t.orders.length = 1 ∧ t.slots = 0 ∧ t.laps = 0 ∧ t.joins = 0 :=
  ((program s (n-s)).term i).same_order (by rwa [Nat.sub_add_cancel hs])

end KSVacuum.Perturbed.Variance.Roots
