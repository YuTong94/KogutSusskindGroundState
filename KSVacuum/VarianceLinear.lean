import KSVacuum.VarianceOrders

/-!
# Differentiating cubic combinations with respect to the field and time
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def speed (t : ℝ) (U : Fields I) (x : I → ℝ) :=
  U 1 x + 2*t*U 2 x + 3*t^2*U 3 x

omit [Fintype I] in
theorem cubic_deriv (U : Fields I) (x : I → ℝ) (t : ℝ) :
    HasDerivAt (fun u => cubic u U x) (speed t U x) t := by
  unfold cubic speed
  convert ((((hasDerivAt_const _ _).add ((hasDerivAt_id' t).mul_const (U 1 x))).add
    (((hasDerivAt_id' t).pow 2).mul_const (U 2 x))).add
    (((hasDerivAt_id' t).pow 3).mul_const (U 3 x))) using 1
  norm_num

theorem Data.derivative (h : Data p U) (i : I) : Data p (fun n => grad i (U n)) :=
  fun n => (h n).derivative i

theorem Data.grad_cubic (h : Data p U) (i : I) (z : ℝ) :
    grad i (cubic z U) = cubic z (fun n => grad i (U n)) := by
  funext x
  have a := (((((h 0).diff x).hasFDerivAt.add (((h 1).diff x).hasFDerivAt.const_mul z)).add
    (((h 2).diff x).hasFDerivAt.const_mul (z^2))).add
    (((h 3).diff x).hasFDerivAt.const_mul (z^3))).fderiv
  exact congrArg (fun A : (I → ℝ) →L[ℝ] ℝ => A (Hessian.Coordinates.axis i)) a

theorem Data.lap_cubic (h : Data p U) (z : ℝ) (x : I → ℝ) :
    lap (cubic z U) x = cubic z (fun n => lap (U n)) x := by
  unfold lap
  simp_rw [h.grad_cubic,fun i => (h.derivative i).grad_cubic]
  simp only [cubic,sum_add_distrib,mul_sum]

theorem Data.join_cubic (h : Data p U) {V : Fields I} (v : Data p V)
    (z t : ℝ) (x : I → ℝ) :
    join (cubic z U) (cubic t V) x =
      cubic z (fun n => cubic t (fun m => join (U n) (V m))) x := by
  unfold join
  simp_rw [h.grad_cubic,v.grad_cubic]
  simp only [cubic,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

end KSVacuum.Perturbed.Variance
