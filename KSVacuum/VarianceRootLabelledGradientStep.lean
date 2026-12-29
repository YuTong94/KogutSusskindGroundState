import KSVacuum.VarianceRootLabelledCommutation

/-!
# A gradient recursion retaining the marked derivative on the left branch
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {J : Type} [Fintype J] {x : J → ℝ} {f g : (J → ℝ) → ℝ}
    {p : (J → ℝ) → J → ℝ} {U : Fields J} {i j : J} {r s n : ℕ}

theorem grad_coeff_step (h : Data p U) (s r : ℕ) (i : J) :
    grad i (coeff U (s+1) r) = fun y => (2*((s:ℝ)+1))⁻¹ *
      (lap (grad i (coeff U s r)) y -
        ∑ b ∈ range (s+1), ∑ a ∈ range (r+1),
          (join (grad i (coeff U b a)) (coeff U (s-b) (r-a)) y +
            join (grad i (coeff U (s-b) (r-a))) (coeff U b a) y)) := by
  let Z (b a : ℕ) := join (coeff U b a) (coeff U (s-b) (r-a))
  let F (b : ℕ) := fun y => ∑ a ∈ range (r+1), Z b a y
  let Y := fun y => ∑ b ∈ range (s+1), F b y
  have z (b a : ℕ) : Regular p (Z b a) := (h.regular b a).pair (h.regular _ _)
  have f (b : ℕ) : Regular p (F b) := Regular.sum fun a _ => z b a
  have d : Regular p Y := Regular.sum fun b _ => f b
  have eq : coeff U (s+1) r =
      fun y => (2*((s:ℝ)+1))⁻¹ * (lap (coeff U s r) y - Y y) := by
    funext y
    rw [← div_eq_inv_mul,eq_div_iff (by positivity),mul_comm]
    exact recursion U r s y
  have g : grad i Y = fun y => ∑ b ∈ range (s+1), ∑ a ∈ range (r+1),
      (join (grad i (coeff U b a)) (coeff U (s-b) (r-a)) y +
        join (grad i (coeff U (s-b) (r-a))) (coeff U b a) y) := by
    unfold Y
    rw [grad_sum (F := F) (fun b _ => f b)]
    funext y
    refine sum_congr rfl fun b _ => ?_
    unfold F
    rw [grad_sum (F := Z b) (fun a _ => z b a)]
    refine sum_congr rfl fun a _ => ?_
    exact congrFun (grad_pair (h.regular b a) (h.regular (s-b) (r-a)) i) y
  rw [eq,grad_scale ((h.regular s r).laplacian.sub d),
    grad_difference (h.regular s r).laplacian d,grad_laplacian (h.regular s r),g]

theorem portion_step (U W : Fields J) (s r : ℕ) :
    portion U W (s+1) r = fun y => (2*((s:ℝ)+1))⁻¹ *
      (lap (portion U W s r) y -
        ∑ b ∈ range (s+1), ∑ a ∈ range (r+1),
          join (portion U W b a) (coeff U (s-b) (r-a)) y) := by
  funext y
  rw [← div_eq_inv_mul,eq_div_iff (by positivity),mul_comm]
  exact step U W s r y

end KSVacuum.Perturbed.Variance.Roots
