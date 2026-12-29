import KSVacuum.VarianceRootExteriorGradient

/-!
# Retaining the first input root when the second gradient also changes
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

variable {F H : (I → ℝ) → ℝ} (l₀ : 0 ≤ L) (m₀ : 0 ≤ M)

include p l in
omit [Fintype I] in
theorem transfer_weight (a : I) (S : ℕ) (i j : I) :
    depthWeight G (α/2/2) a S j * attenuate G (β/2) j i ≤
      depthWeight G (α/2/2) a S i * attenuate G (β/2/2) i j := by
  apply (mul_le_mul_of_nonneg_right (depth_move (half_pos (half_pos p)) a S i j)
    (attenuate_pos G (β/2) j i).le).trans
  rw [mul_assoc,attenuate,attenuate,← exp_add,G.flip j i]
  apply mul_le_mul_of_nonneg_left _ depth_pos.le
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right l (G.nonneg i j)])

theorem split_product {x y z w P Q A B : ℝ} (b : 0 ≤ B)
    (u : |x-z| ≤ P) (v : |y| ≤ A) (r : |z| ≤ B) (s : |y-w| ≤ Q) :
    |x*y-z*w| ≤ P*A+B*Q := by
  rw [show x*y-z*w = (x-z)*y + z*(y-w) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u))
    (mul_le_mul r s (abs_nonneg _) b)

def pairChange (V β B C R L M : ℝ) (d : ℕ) :=
  (gradientChange V β B C R d * L + B * M) * price V (β/2) d

include p q geo v r b c l u w m l₀ m₀ in
theorem join_comparison (hx : x ∈ closedBall 0 (R/2))
    (f₀ : ∀ j, |grad j F x| ≤ L)
    (h₀ : ∀ j, |grad j F x - grad j H x| ≤ M * depthWeight G (α/2/2) a S j) :
    |join f F x - join g H x| ≤
      pairChange V β B C R L M d * depthWeight G (α/2/2/2) a S i := by
  let C₀ := gradientChange V β B C R d
  let W := depthWeight G (α/2/2) a S
  have e : 0 ≤ C₀ := gradient_change_nonneg q v r b c d
  have n : 0 ≤ C₀ * L + B * M := by positivity
  have t (j : I) :
      |grad j f x * grad j F x - grad j g x * grad j H x| ≤
      (C₀*L+B*M) * W i * attenuate G (β/2/2) i j := by
    have f₁ := gradient_comparison p q geo v r b c u w m hx j
    have f₂ := ((w x).charged j).value
    have p₁ : 0 ≤ W i := depth_pos.le
    apply (split_product (mul_nonneg b (attenuate_pos ..).le) f₁ (f₀ j) f₂ (h₀ j)).trans
    rw [add_mul,add_mul]
    apply add_le_add
    · calc
        _ = C₀*L*W i*attenuate G (β/2) i j := by unfold C₀ W; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (attenuate_mono G (by linarith) i j) (by positivity)
    calc
      _ = B*M*(W j * attenuate G β i j) := by unfold W; ring
      _ ≤ _ := by
        rw [mul_assoc (B*M)]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg b m₀)
        rw [attenuate_symm G β i j]
        exact (mul_le_mul_of_nonneg_left (attenuate_mono G (by linarith) j i)
          depth_pos.le).trans (transfer_weight p l a S i j)
  rw [join,join,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun j _ => t j)).trans
  rw [← mul_sum,pairChange,mul_right_comm (C₀*L+B*M)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (geo.shell v (half_pos q) i) n)
    (depth_mono (by linarith) a S i) depth_pos.le
    (mul_nonneg n (price_nonneg v (half_pos q) d))

end KSVacuum.Perturbed.Variance.Roots
