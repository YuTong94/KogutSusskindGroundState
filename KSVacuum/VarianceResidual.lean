import KSVacuum.VarianceCancellation

/-!
# The exact fourth-order factor in the scalar residual
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def residual (U : Fields I) (z t : ℝ) (x : I → ℝ) :=
  rate U z t x - z/2*lap (flow U z t) x + z/2*join (flow U z t) (flow U z t) x

def remainder (U : Fields I) (z t : ℝ) (x : I → ℝ) :=
    (join (order U t 0) (order U t 3) x +
      join (order U t 1) (order U t 2) x +
      join (order U t 2) (order U t 1) x +
      join (order U t 3) (order U t 0) x) +
    z^1*(join (order U t 1) (order U t 3) x +
      join (order U t 2) (order U t 2) x +
      join (order U t 3) (order U t 1) x) +
    z^2*(join (order U t 2) (order U t 3) x +
      join (order U t 3) (order U t 2) x) +
    z^3*(join (order U t 3) (order U t 3) x) -
    lap (order U t 3) x

theorem Data.factor (h : Data p U) (z t : ℝ) (x : I → ℝ) :
    residual U z t x = z^4/2*remainder U z t x := by
  rw [residual,flow,rate,(h.orders t).lap_cubic,(h.orders t).join_cubic (h.orders t)]
  simp only [cubic,cancel_zero,remainder]
  linear_combination (z/2)*h.cancel1 t x + (z^2/2)*h.cancel2 t x + (z^3/2)*h.cancel3 t x

theorem Data.residual_reg (h : Data p U) (z t : ℝ) : Regular p (residual U z t) :=
  ((h.rate_reg z t).sub ((h.flow_reg z t).laplacian.scale (z/2))).add
    (((h.flow_reg z t).pair (h.flow_reg z t)).scale (z/2))

end KSVacuum.Perturbed.Variance
