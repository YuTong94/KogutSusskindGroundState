import KSVacuum.VarianceDiagonal

/-!
# Exact cancellation through degree three in the rescaled heat equation
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

theorem cancel_zero (U : Fields I) (t : ℝ) (x : I → ℝ) :
    velocity U t 0 x = 0 := by norm_num [velocity,layer,speed]

theorem Data.cancel1 (h : Data p U) (t : ℝ) (x : I → ℝ) :
    2*velocity U t 1 x = lap (order U t 0) x -
      (join (order U t 0) (order U t 0) x) := by
  have e0 := recursion U 0 0 x
  simp only [order,velocity]
  rw [(h.layers 0).lap_cubic,
    (h.layers 0).join_cubic (h.layers 0)]
  norm_num [cubic,speed,layer,sum_range_succ,lap_zero,zero_join,join_zero] at e0 ⊢
  linear_combination e0

theorem Data.cancel2 (h : Data p U) (t : ℝ) (x : I → ℝ) :
    2*velocity U t 2 x = lap (order U t 1) x -
      (join (order U t 0) (order U t 1) x +
       join (order U t 1) (order U t 0) x) := by
  have e0 := recursion U 1 0 x
  have e1 := recursion U 0 1 x
  simp only [order,velocity]
  rw [(h.layers 1).lap_cubic,
    (h.layers 0).join_cubic (h.layers 1),
    (h.layers 1).join_cubic (h.layers 0)]
  norm_num [cubic,speed,layer,sum_range_succ,lap_zero,zero_join,join_zero] at e0 e1 ⊢
  linear_combination e0 + t^1*e1

theorem Data.cancel3 (h : Data p U) (t : ℝ) (x : I → ℝ) :
    2*velocity U t 3 x = lap (order U t 2) x -
      (join (order U t 0) (order U t 2) x +
       join (order U t 1) (order U t 1) x +
       join (order U t 2) (order U t 0) x) := by
  have e0 := recursion U 2 0 x
  have e1 := recursion U 1 1 x
  have e2 := recursion U 0 2 x
  simp only [order,velocity]
  rw [(h.layers 2).lap_cubic,
    (h.layers 0).join_cubic (h.layers 2),
    (h.layers 1).join_cubic (h.layers 1),
    (h.layers 2).join_cubic (h.layers 0)]
  norm_num [cubic,speed,layer,sum_range_succ,lap_zero,zero_join,join_zero] at e0 e1 e2 ⊢
  linear_combination e0 + t^1*e1 + t^2*e2

end KSVacuum.Perturbed.Variance
