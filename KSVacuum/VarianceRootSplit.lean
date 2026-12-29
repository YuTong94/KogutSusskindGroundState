import KSVacuum.VarianceRootLinear

/-!
# The first operand supplies the root in the ordered heat recursion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}

/-- The first input supplies every unmarked branch. The second input supplies the
distinguished leaf reached by descending to the left at every ordered join. -/
def portion (U A : Fields I) : ℕ → Fields I
  | 0 => A
  | s+1 => fun r x =>
    (lap (portion U A s r) x -
       ∑ b ∈ range (s+1), ∑ a ∈ range (r+1),
          join (portion U A (min b s) a) (coeff U (s-b) (r-a)) x) / (2*((s:ℝ)+1))
termination_by s => s
decreasing_by all_goals omega

theorem seed (U A : Fields I) (r : ℕ) : portion U A 0 r = A r := by rw [portion]

theorem step (U A : Fields I) (s r : ℕ) (x : I → ℝ) :
    2*((s:ℝ)+1) * portion U A (s+1) r x = lap (portion U A s r) x -
       ∑ b ∈ range (s+1), ∑ a ∈ range (r+1),
          join (portion U A b a) (coeff U (s-b) (r-a)) x := by
  rw [portion,mul_div_cancel₀ _ (by positivity)]
  congr 1
  apply sum_congr rfl
  intro b hb
  rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hb))]

theorem all_roots (U : Fields I) (s r : ℕ) : portion U U s r = coeff U s r := by
  induction s using Nat.strong_induction_on generalizing r with
  | ind s ih =>
    cases s with
    | zero => rw [initial,seed]
    | succ s =>
      funext x
      apply mul_left_cancel₀ (show 2*((s:ℝ)+1) ≠ 0 by positivity)
      rw [step,recursion,ih s (by omega)]
      congr 1
      apply sum_congr rfl
      intro b hb
      rw [mem_range] at hb
      exact sum_congr rfl fun a _ => by rw [ih b hb]

theorem portion_regular (h : Data p U) (a : Data p A) (s r : ℕ) :
    Regular p (portion U A s r) := by
  induction s using Nat.strong_induction_on generalizing r with
  | ind s ih =>
    cases s with
    | zero => rw [seed]; exact a r
    | succ s =>
      rw [portion]
      simp only [div_eq_inv_mul]
      apply Regular.scale
      refine (ih s (by omega) r).laplacian.sub (Regular.sum fun b _ => ?_)
      exact Regular.sum fun j _ => (ih (min b s) (by omega) j).pair (h.regular _ _)

variable {J : Type} [Fintype J] {W : J → Fields I}

structure Split (p : (I → ℝ) → I → ℝ) (U : Fields I) (W : J → Fields I) : Prop where
  valid : ∀ j, Data p (W j)
  together : ∀ r, U r = fun y => ∑ j, W j r y

namespace Split
variable (d : Split p U W)
include d

theorem data : Data p U := by
  intro r
  rw [d.together]
  exact Regular.sum fun j _ => d.valid j r

theorem regular (j : J) (s r : ℕ) : Regular p (portion U (W j) s r) :=
  portion_regular d.data (d.valid j) s r

theorem components (s r : ℕ) :
    coeff U s r = fun y => ∑ j, portion U (W j) s r y := by
  induction s using Nat.strong_induction_on generalizing r with
  | ind s ih =>
    cases s with
    | zero => simp only [initial,seed,d.together]
    | succ s =>
      funext y
      apply mul_left_cancel₀ (show 2*((s:ℝ)+1) ≠ 0 by positivity)
      rw [recursion,mul_sum]
      simp_rw [step]
      rw [sum_sub_distrib]
      congr 1
      · rw [ih s (by omega)]
        exact congrFun (lap_sum (F := fun j => portion U (W j) s r)
          (T := univ) (fun j _ => d.regular j s r)) y
      rw [sum_comm (s := (univ : Finset J))]
      apply sum_congr rfl
      intro b hb
      rw [mem_range] at hb
      rw [sum_comm (s := (univ : Finset J))]
      apply sum_congr rfl
      intro a _
      rw [ih b hb]
      exact congrFun (join_sum_left (F := fun j => portion U (W j) b a)
        (T := univ) (fun j _ => d.regular j b a) (coeff U (s-b) (r-a))) y

theorem rooted_step (j : J) (s r : ℕ) (x : I → ℝ) :
    2*((s:ℝ)+1) * portion U (W j) (s+1) r x = lap (portion U (W j) s r) x -
      ∑ b ∈ range (s+1), ∑ a ∈ range (r+1), ∑ k,
        join (portion U (W j) b a) (portion U (W k) (s-b) (r-a)) x := by
  rw [step]
  congr 1
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [d.components]
  exact congrFun (join_sum_right (portion U (W j) b a)
    (F := fun k => portion U (W k) (s-b) (r-a)) (T := univ)
    (fun k _ => d.regular k _ _)) x

end Split

end KSVacuum.Perturbed.Variance.Roots
