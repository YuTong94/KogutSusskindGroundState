import KSVacuum.RectForceZero
import KSVacuum.HessianChartTaylor

/-!
# A quadratic bound for every rooted term at small parent curvature
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open Jets Metric TreeChart TreeChart.Series Hessian.Coordinates
variable {δ ε ρ C : ℝ} {V : Edge n m l → GroupQ} (w : Window k)
  (b : Curvature V (w.parent/2)) (e : Edge N M T) {X Y : Edge n m l → Color}
  {u y : P.Scalar → ℝ}
variable (hV : Curvature V δ) (lδ : δ ≤ w.parent/2)
  (size : FitsWindow n m l 11) (q : 2*(11:ℕ)*δ ≤ w.chartSize)
variable {d : ℕ} {A : Coefficient d} {α J : ℝ}
  (hd : 2 ≤ d) (s : Controlled A α J) (p : 0 < α)
  (h : δ ≤ w.core) (i : P.Scalar)

def slope (w : Window k) := 4 * childCost w + 4 * motion w

theorem slope_nonneg (w : Window k) : 0 ≤ slope w :=
  add_nonneg (mul_nonneg (by norm_num) (childCost_nonneg w)) (mul_nonneg (by norm_num) (motion_nonneg w))

def amplitude (w : Window k) (α : ℝ) (d : ℕ) := Series.cost α d * (slope w)^d

theorem amplitude_nonneg (w : Window k) (p : 0 < α) (d : ℕ) : 0 ≤ amplitude w α d :=
  mul_nonneg (Series.cost_pos p).le (pow_nonneg (slope_nonneg w) _)

include hV lδ size q

theorem child_curvature (e : δ ≤ ρ) (t : ‖u‖ ≤ ρ) (l : ρ ≤ w.core) :
    Curvature (P.fields w V (P.bundle u)) (slope w * ρ) := by
  have a := motion_nonneg w
  have b := childCost_nonneg w
  have h := P.zero_curvature w hV lδ size q
  have g : 0 ≤ motion w * ρ := mul_nonneg a ((norm_nonneg _).trans t)
  refine (nearby_curvature h g (fun i =>
    (P.free_motion w (hV.mono lδ) i (t.trans l)).trans (mul_le_mul_of_nonneg_left t a))).mono ?_
  rw [slope,add_mul,mul_assoc 4 (motion w)]
  exact add_le_add (mul_le_mul_of_nonneg_left e (by positivity)) le_rfl

include hd s p in
theorem root_quadratic (e : δ ≤ ρ) (l : ρ ≤ w.core)
    (t : u ∈ closedBall 0 ρ) :
    |P.rootAction w A V x u| ≤ amplitude w α d * J * ρ^2 := by
  rw [mem_closedBall,dist_zero_right] at t
  have q₁ := (norm_nonneg _).trans t
  have q₂ := l.trans (min_le_left _ _)
  have z := pow_le_pow_of_le_one q₁ q₂ hd
  have c := tensor_nonneg s
  have a := amplitude_nonneg w p d
  apply (s.estimate (root x) p (P.child_curvature w hV lδ size q e t l)).trans
  rw [mul_pow,← mul_assoc]
  change amplitude w α d * ρ^d * J ≤ _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left z (mul_nonneg a c)

end KSVacuum.Haar.Forest.Rect.Mesh
