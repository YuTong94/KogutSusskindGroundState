import KSVacuum.VarianceRootSpatialNorm

/-!
# An exterior change at a root also controls each of its free gradients
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} {G : Hessian.Grid I} {i j k a : I}
  {α β γ η B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : I → ℝ} {f g : (I → ℝ) → ℝ}
  {H K P Q : Mat I}
  (p : 0 < α) (q : 0 < β) (l : α ≤ β)
variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)
variable (r : 0 < R) (b : 0 ≤ B) (c : 0 ≤ C)
  (u : ∀ x, Test x 4 (attenuate G β i) B f)
  (w : ∀ x, Test x 4 (attenuate G β i) B g)
  (m : ∀ y ∈ closedBall 0 R, |f y - g y| ≤ C * depthWeight G α a S i)


def gradientChange (V β B C R : ℝ) (d : ℕ) := firstLoss V β B C R d + 2*B

def secondLoss (V β B C R : ℝ) (d : ℕ) :=
  firstLoss V β B (firstLoss V β B C R d) (R/2) d

def traceChange (V β B C R : ℝ) (d : ℕ) :=
  (secondLoss V β B C R d + 2*B) * price V β d

include u w in
theorem gradient_point (j : I) :
    |grad j f x - grad j g x| ≤ 2*B * attenuate G β i j := by
  rw [two_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add ((u x).charged j).value ((w x).charged j).value)

include u w in
theorem second_point (j : I) :
    |grad j (grad j f) x - grad j (grad j g) x| ≤ 2*B * attenuate G β i j := by
  rw [two_mul,add_mul]
  exact (abs_sub _ _).trans
    (add_le_add (((u x).charged j).derivative j).value (((w x).charged j).derivative j).value)

theorem axis_difference {Z : ℝ} (h : ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ Z) (j : I) :
    |grad j f x - grad j g x| ≤ Z := by
  rw [← Real.norm_eq_abs]
  change ‖(fderiv ℝ f x - fderiv ℝ g x) (axis j)‖ ≤ _
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (axis_norm _))).trans h

include q v r b c

theorem first_nonneg (d : ℕ) : 0 ≤ firstLoss V β B C R d :=
  nextCost_nonneg c (mul_nonneg (mul_nonneg zero_le_two b) (factor_nonneg q v d 2)) r

theorem gradient_change_nonneg (d : ℕ) : 0 ≤ gradientChange V β B C R d :=
  add_nonneg (first_nonneg q v r b c d) (mul_nonneg zero_le_two b)

theorem second_nonneg (d : ℕ) : 0 ≤ secondLoss V β B C R d :=
  first_nonneg q v (half_pos r) b (first_nonneg q v r b c d) d

include p geo u w m

theorem first_comparison (hx : x ∈ closedBall 0 (R/2)) (j : I) :
    |grad j f x - grad j g x| ≤ firstLoss V β B C R d * depthWeight G (α/2) a S i :=
  axis_difference (gradient_difference q p geo v r c b
    (fun y _ => (u y).mono (by norm_num)) (fun y _ => (w y).mono (by norm_num)) m hx) j

theorem gradient_comparison (hx : x ∈ closedBall 0 (R/2)) (j : I) :
    |grad j f x - grad j g x| ≤
      gradientChange V β B C R d * depthWeight G (α/2/2) a S i * attenuate G (β/2) i j :=
  depth_split (first_nonneg q v r b c d) (mul_nonneg zero_le_two b)
    (first_comparison p q geo v r b c u w m hx j) (gradient_point u w j)

theorem second_comparison (hx : x ∈ closedBall 0 (R/2/2)) (j : I) :
    |grad j (grad j f) x - grad j (grad j g) x| ≤
      (secondLoss V β B C R d + 2*B) * depthWeight G (α/2/2/2) a S i * attenuate G (β/2) i j := by
  have t := gradient_difference q (half_pos p) geo v (half_pos r) (first_nonneg q v r b c d) b
    (fun y _ => ((u y).derivative j).mono (by norm_num))
    (fun y _ => ((w y).derivative j).mono (by norm_num))
    (fun _ hy => first_comparison p q geo v r b c u w m hy j) hx
  exact depth_split (second_nonneg q v r b c d) (mul_nonneg zero_le_two b)
    (axis_difference t j) (second_point u w j)

theorem lap_comparison (hx : x ∈ closedBall 0 (R/2/2)) :
    |lap f x - lap g x| ≤ traceChange V β B C R d * depthWeight G (α/2/2/2) a S i := by
  rw [lap,lap,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun j _ => second_comparison p q geo v r b c u w m hx j).trans
  rw [← mul_sum,traceChange,mul_right_comm (secondLoss V β B C R d + 2*B)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (geo.shell v q i)
    (add_nonneg (second_nonneg q v r b c d) (mul_nonneg zero_le_two b))) depth_pos.le

end KSVacuum.Perturbed.Variance.Roots
