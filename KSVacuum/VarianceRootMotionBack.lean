import KSVacuum.VarianceRootDistance
import KSVacuum.VarianceRootMorse

/-!
# Exterior comparison of inverse points using the common interior image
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
variable [DecidableEq I] {c : ℝ} {U W : (I → ℝ) → Mat I}
  (h : Family G γ c M V d R L U) (w : Family G γ c M V d R L W)
  (s : Small V γ c M d L R) (r : 0 < R)


def innerScale (V γ c M R L : ℝ) (d : ℕ) :=
  min (cutScale V γ c M R d / 2)
    (min (integrationScale V γ c M R L d) (R/4) / (1+2*rootCost V γ c M d))

def backward (R : ℝ) (U : (I → ℝ) → Mat I) :=
  back (chart U) (closedBall 0 R)

theorem inner_le : innerScale V γ c M R L d ≤ cutScale V γ c M R d / 2 := min_le_left _ _

include h r

omit [DecidableEq I] in
theorem inner_positive : 0 < innerScale V γ c M R L d := by
  have b := h.center.rootCost_nonneg h.volume d
  exact lt_min (half_pos (h.cutScale_pos r))
    (div_pos (lt_min (h.integration_pos r) (by positivity)) (by positivity))

variable (hx : x ∈ closedBall 0 (innerScale V γ c M R L d))
include hx

omit [DecidableEq I] in
theorem inside_image : x ∈ closedBall 0 (2 * cutScale V γ c M R d) :=
  closedBall_subset_closedBall (inner_le.trans (by linarith [h.cutScale_pos r])) hx

include s

theorem backward_image :
    backward R U x ∈ ball 0 R ∧ chart U (backward R U x) = x :=
  h.inner_inverse s r x (inside_image h r hx)

theorem backward_zone :
    backward R U x ∈ closedBall 0 (integrationScale V γ c M R L d) ∧
      backward R U x ∈ closedBall 0 (R/4) := by
  have z := backward_image h s r hx
  have v := (h.inverse s).2.2 _ (ball_subset_closedBall z.1) 0 (mem_closedBall_self h.radius)
  rw [chart_zero,z.2,sub_zero,sub_zero] at v
  have m := h.center.rootCost_nonneg h.volume d
  have t := (le_div_iff₀ (by positivity)).mp (le_min_iff.mp (mem_closedBall_zero_iff.mp hx)).2
  have e : ‖backward R U x‖ ≤ min (integrationScale V γ c M R L d) (R/4) :=
    v.trans (by nlinarith only [t,norm_nonneg x])
  exact ⟨mem_closedBall_zero_iff.mpr (le_min_iff.mp e).1,mem_closedBall_zero_iff.mpr (le_min_iff.mp e).2⟩

include w p q in
theorem inverse_difference (b : 0 ≤ B) (l : α ≤ β/2)
    (k : ∀ z ∈ closedBall 0 (2 * cutScale V γ c M R d),
      VectorTest G β 8 C z (backward R U))
    (j : ∀ z ∈ closedBall 0 (R/2), ∀ i, |chart U z i - chart W z i| ≤ B * depthWeight G α a S i)
    (i : I) :
    |backward R U x i - backward R W x i| ≤ C * price V β d * B * depthWeight G α a S i := by
  have y := backward_image w s r hx
  have z := backward_zone w s r hx
  have l₀ : chart U (backward R W x) ∈ closedBall 0 (2 * cutScale V γ c M R d) :=
    closedBall_subset_closedBall (by linarith [h.cutScale_pos r]) (h.small_image ⟨_,z.1,rfl⟩)
  have e : backward R U (chart U (backward R W x)) = backward R W x :=
    back_eq (h.inverse s).1 (ball_subset_closedBall y.1)
  have q₀ := depth_variation p q h.geometry h.volume (convex_closedBall _ _)
    (f := fun z => backward R U z i) (fun z hz => k z hz i) (by norm_num) l b
    (inside_image h r hx) l₀ (a := a) (S := S) (fun v => by
      have u := j _ (closedBall_subset_closedBall (by linarith : R/4 ≤ R/2) z.2) v
      rw [y.2,abs_sub_comm] at u
      exact u)
  rw [e] at q₀
  exact q₀

end KSVacuum.Perturbed.Variance.Roots
