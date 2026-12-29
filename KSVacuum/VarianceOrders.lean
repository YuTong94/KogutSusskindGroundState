import KSVacuum.VarianceDifferential

/-!
# Four input orders and the ordered gradient and Laplacian recursion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

abbrev Fields (I : Type) := ℕ → (I → ℝ) → ℝ

def cubic (z : ℝ) (U : Fields I) (x : I → ℝ) :=
  U 0 x + z*U 1 x + z^2*U 2 x + z^3*U 3 x

def Data (p : (I → ℝ) → I → ℝ) (U : Fields I) := ∀ n, Regular p (U n)

theorem Data.cubic_reg (h : Data p U) (z : ℝ) : Regular p (cubic z U) :=
  (((h 0).add ((h 1).scale z)).add ((h 2).scale (z^2))).add ((h 3).scale (z^3))

def coeff (U : Fields I) : ℕ → Fields I
  | 0 => U
  | s+1 => fun r x =>
    (lap (coeff U s r) x -
       ∑ b ∈ range (s+1), ∑ a ∈ range (r+1),
          join (coeff U (min b s) a) (coeff U (s-b) (r-a)) x) / (2*((s:ℝ)+1))
termination_by s => s
decreasing_by all_goals omega

theorem initial (U : Fields I) (r : ℕ) : coeff U 0 r = U r := by rw [coeff]

theorem recursion (U : Fields I) (r s : ℕ) (x : I → ℝ) :
    2*((s:ℝ)+1) * coeff U (s+1) r x = lap (coeff U s r) x -
       ∑ b ∈ range (s+1), ∑ a ∈ range (r+1),
          join (coeff U b a) (coeff U (s-b) (r-a)) x := by
  rw [coeff,mul_div_cancel₀ _ (by positivity)]
  congr 1
  apply sum_congr rfl
  intro b hb
  rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hb))]

theorem Data.regular (h : Data p U) (s r : ℕ) : Regular p (coeff U s r) := by
  induction s using Nat.strong_induction_on generalizing r with
  | ind s ih =>
    cases s with
    | zero => rw [initial]; exact h r
    | succ s =>
      rw [coeff]
      simp only [div_eq_inv_mul]
      apply Regular.scale
      refine (ih s (by omega) r).laplacian.sub (Regular.sum fun b hb => ?_)
      rw [mem_range] at hb
      exact Regular.sum fun a _ => (ih (min b s) (by omega) a).pair (ih (s-b) (by omega) (r-a))

end KSVacuum.Perturbed.Variance
