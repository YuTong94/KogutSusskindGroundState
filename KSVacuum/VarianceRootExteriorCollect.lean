import KSVacuum.VarianceRootExteriorPair

/-!
# Summing changes of second-operand gradients over the root multiplicities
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
variable {J : Type} [Fintype J] {ρ : J → I} (o : Occupancy ρ D) (hD : 0 ≤ D)
  {Y Z : J → (I → ℝ) → ℝ}


def gradientFold (V β B D : ℝ) (d : ℕ) := B * (D * price V β d)

def gradientSpread (V β B C D R : ℝ) (d : ℕ) :=
  gradientChange V β B C R d * (D * price V (β/2) d)

include q v b hD

theorem fold_nonneg (d : ℕ) : 0 ≤ gradientFold V β B D d :=
  mul_nonneg b (mul_nonneg hD (price_nonneg v q d))

include r c in
theorem spread_nonneg (d : ℕ) : 0 ≤ gradientSpread V β B C D R d :=
  mul_nonneg (gradient_change_nonneg q v r b c d) (mul_nonneg hD (price_nonneg v (half_pos q) d))

include geo o

theorem gradient_total (i : I) (u : ∀ j, Test x 4 (attenuate G β (ρ j)) B (Y j)) :
    |∑ j, grad i (Y j) x| ≤ gradientFold V β B D d := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (o.shell geo v q hD i) b)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  apply ((u j).charged i).value.trans
  rw [attenuate_symm]
  exact mul_le_mul_of_nonneg_left (attenuate_mono G (half_le_self q.le) i (ρ j)) b

include p l r c in
theorem gradient_total_difference (hx : x ∈ closedBall 0 (R/2)) (i : I)
    (u : ∀ j x, Test x 4 (attenuate G β (ρ j)) B (Y j))
    (w : ∀ j x, Test x 4 (attenuate G β (ρ j)) B (Z j))
    (m : ∀ j, ∀ x ∈ closedBall 0 R, |Y j x - Z j x| ≤ C * depthWeight G α a S (ρ j)) :
    |(∑ j, grad i (Y j) x) - ∑ j, grad i (Z j) x| ≤
      gradientSpread V β B C D R d * depthWeight G (α/2/2) a S i := by
  let U := gradientChange V β B C R d
  have h₀ := gradient_change_nonneg q v r b c d
  have y (j : J) :
      |grad i (Y j) x - grad i (Z j) x| ≤
      U * depthWeight G (α/2/2) a S i * attenuate G (β/2/2) i (ρ j) := by
    apply (gradient_comparison p q geo v r b c (u j) (w j) (m j) hx i).trans
    rw [mul_assoc,mul_assoc U]
    exact mul_le_mul_of_nonneg_left (transfer_weight p l a S i (ρ j)) h₀
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun j _ => y j)).trans
  rw [← mul_sum,gradientSpread,mul_right_comm U]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (o.shell geo v (half_pos q) hD i) h₀) depth_pos.le

end KSVacuum.Perturbed.Variance.Roots
