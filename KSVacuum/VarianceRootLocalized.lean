import KSVacuum.VarianceRootJointCost
import KSVacuum.VarianceRootMarked
import KSVacuum.HessianChartInterpolation

/-!
# Interpolating mixed derivatives of a spatially localized gradient
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
variable {I : Type} [Fintype I] {x : I → ℝ} {T : E → (I → ℝ) → ℝ}
variable {G : Hessian.Grid I} {α β V R : ℝ} {d : ℕ}
  {a b : E × (I → ℝ)} {i j : I} (geo : G.Growth V d) (v₀ : 0 ≤ V) (p₀ : 0 < α)
  (hr : 0 < R) (l : b ∈ closedBall a (R/2)) (m : 0 ≤ B)


omit [NormedSpace ℝ E] in
theorem interior_translate {y : E} (e : y ∈ closedBall z (R/2))
    {w : E} (q : ‖w‖ ≤ R/2) : y+w ∈ closedBall z R := by
  rw [mem_closedBall] at e ⊢
  have t : dist (y+w) y = ‖w‖ := by rw [dist_eq_norm_sub,add_sub_cancel_left]
  linarith only [dist_triangle (y+w) y z,t,e,q]

theorem cost_interior {y : E} (h : ∀ w ∈ closedBall z R, Costed K w u)
    (s : ∀ w ∈ closedBall z R, ‖u w‖ ≤ B * exp (-α))
    (hr : 0 < R) (m : 0 ≤ B) (e : 0 ≤ α) (t : y ∈ closedBall z (R/2)) :
    Costed (fun n => interpolated B (R/2) K n * exp (-(α/2^n))) y u := by
  refine ⟨(h y (closedBall_subset_closedBall (half_le_self hr.le) t)).smooth,fun n => ?_⟩
  have q : ∀ w : E, ‖w‖ ≤ R/2 → ∀ j : ℕ, ContDiffAt ℝ j (fun w => u (y+w)) w :=
    fun w p j => ((h _ (interior_translate t p)).smooth.of_le (by simp)).comp
      (f := fun w => y+w) w (contDiffAt_const.add contDiffAt_id)
  have d := Coordinates.interpolate (K := K) (half_pos hr) e m q
    (fun _ p => s _ (interior_translate t p))
    (fun w p j _ => by rw [iteratedFDeriv_comp_add_left]; exact (h _ (interior_translate t p)).bound j) n
  rwa [iteratedFDeriv_comp_add_left,add_zero] at d

def interpolatedRate (α : ℝ) (n : ℕ) := α / 2^n

def gradientCost (B R : ℝ) (K : ℕ → ℝ) :=
  interpolated B (R/2) (fun n => K (n+1))

def weightedCost (G : Hessian.Grid I) (α : ℝ) (K : ℕ → ℝ) (i j : I) (n : ℕ) :=
  K n * attenuate G (interpolatedRate α n) i j

include p₀ in
theorem rate_positive (n : ℕ) : 0 < interpolatedRate α n := by unfold interpolatedRate; positivity

include hr m in
theorem gradient_nonneg (K : ℕ → ℝ) (n : ℕ) : 0 ≤ gradientCost B R K n :=
  interpolated_nonneg (half_pos hr) m _ _

theorem cost_gradient (h : Costed K a T.uncurry) (i : I) :
    Costed (fun n => K (n+1)) a (fun y => grad i (T y.1) y.2) :=
  (Costed.right_derivative (U := T) (z := a.1) (w := a.2) h).evaluate (axis_norm i)

include p₀ hr l m in
theorem localized_gradient (h : ∀ y ∈ closedBall a R, Costed K y T.uncurry)
    (s : ∀ y ∈ closedBall a R, |grad j (T y.1) y.2| ≤ B * attenuate G α i j) :
    Costed (weightedCost G α (gradientCost B R K) i j) b (fun y => grad j (T y.1) y.2) := by
  have u := mul_nonneg p₀.le (G.nonneg i j)
  apply (cost_interior (α := α * G.d i j) (B := B) (fun y hy => cost_gradient (h y hy) j)
    (fun y hy => by rw [Real.norm_eq_abs,← neg_mul]; exact s y hy) hr m u l).mono
  intro n
  unfold weightedCost gradientCost attenuate interpolatedRate
  exact le_of_eq (by congr 2; ring)

end KSVacuum.Perturbed.Variance.Roots
