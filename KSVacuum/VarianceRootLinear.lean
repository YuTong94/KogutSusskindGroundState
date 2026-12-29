import KSVacuum.VarianceOrders

/-!
# Distributing the variance operators over a finite family of roots
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}
variable {J : Type} {T : Finset J} {F : J → (I → ℝ) → ℝ}

theorem grad_sum (h : ∀ j ∈ T, Regular p (F j)) (i : I) :
    grad i (fun y => ∑ j ∈ T, F j y) = fun y => ∑ j ∈ T, grad i (F j) y := by
  funext y
  have d := HasFDerivAt.fun_sum (u := T) fun j hj => ((h j hj).diff y).hasFDerivAt
  simp only [grad,d.fderiv,_root_.sum_apply]

theorem lap_sum (h : ∀ j ∈ T, Regular p (F j)) :
    lap (fun y => ∑ j ∈ T, F j y) = fun y => ∑ j ∈ T, lap (F j) y := by
  funext y
  unfold lap
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [grad_sum h,grad_sum (F := fun j => grad i (F j))
    (fun j hj => (h j hj).derivative i)]

theorem join_sum_left (h : ∀ j ∈ T, Regular p (F j)) (g : (I → ℝ) → ℝ) :
    join (fun y => ∑ j ∈ T, F j y) g = fun y => ∑ j ∈ T, join (F j) g y := by
  funext y
  unfold join
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [grad_sum h,sum_mul]

theorem join_sum_right (f : (I → ℝ) → ℝ) (h : ∀ j ∈ T, Regular p (F j)) :
    join f (fun y => ∑ j ∈ T, F j y) = fun y => ∑ j ∈ T, join f (F j) y := by
  funext y
  unfold join
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [grad_sum h,mul_sum]

theorem grad_scale (h : Regular p f) (c : ℝ) (i : I) :
    grad i (fun y => c*f y) = fun y => c*grad i f y := by
  funext y
  have e := ((h.diff y).hasFDerivAt.const_mul c).fderiv
  exact congrArg (fun D : (I → ℝ) →L[ℝ] ℝ => D (Hessian.Coordinates.axis i)) e

theorem lap_scale (h : Regular p f) (c : ℝ) :
    lap (fun y => c*f y) = fun y => c*lap f y := by
  funext y
  unfold lap
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [grad_scale h,grad_scale (h.derivative i)]

theorem join_scale (a : Regular p f) (b : Regular p g) (c d : ℝ) :
    join (fun y => c*f y) (fun y => d*g y) = fun y => c*d*join f g y := by
  funext y
  unfold join
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [grad_scale a,grad_scale b]
  ring

end KSVacuum.Perturbed.Variance.Roots
