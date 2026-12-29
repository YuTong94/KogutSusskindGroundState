import KSVacuum.VarianceRootDistance
import KSVacuum.HessianChartInterpolation

/-!
# Operator norm controls from spatial tests and an exterior comparison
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


def spatialFactor (V α : ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => price V α d * spatialFactor V (α/2) d n

include v p in
theorem factor_nonneg (d n : ℕ) : 0 ≤ spatialFactor V α d n := by
  induction n generalizing α with
  | zero => simp [spatialFactor]
  | succ n ih =>
    rw [spatialFactor]
    exact mul_nonneg (price_nonneg v p d) (ih (half_pos p))

include geo v p

theorem test_operator (t : Test x n (attenuate G α i) B f) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ B * spatialFactor V α d n := by
  induction n generalizing α B f with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,spatialFactor,mul_one]
    exact t.value
  | succ n ih =>
    have b := t.pos
    have u := factor_nonneg p v d (n+1)
    rw [← norm_iteratedFDeriv_fderiv]
    refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg b u) fun m => ?_
    apply (continuous_norm _).trans
    let v₀ := ∏ j, ‖m j‖
    have w : 0 ≤ v₀ := prod_nonneg fun _ _ => norm_nonneg _
    have c := factor_nonneg (half_pos p) v d n
    have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (geo.shell v p i) b) c) w
    rw [spatialFactor,← mul_assoc B]
    apply le_trans _ y
    rw [mul_sum,sum_mul,sum_mul]
    refine sum_le_sum fun j _ => ?_
    let T : (((I → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ ℝ (axis j)
    have d₀ : ContDiffAt ℝ n (fderiv ℝ f) x := t.smooth.fderiv_right (by simp)
    have e : iteratedFDeriv ℝ n (grad j f) x m = iteratedFDeriv ℝ n (fderiv ℝ f) x m (axis j) := by
      change iteratedFDeriv ℝ n (T ∘ fderiv ℝ f) x m = _
      rw [T.iteratedFDeriv_comp_left d₀ le_rfl]
      rfl
    rw [← e,← Real.norm_eq_abs]
    exact ((iteratedFDeriv ℝ n (grad j f) x).le_opNorm m).trans
      (mul_le_mul_of_nonneg_right (ih (half_pos p) (t.separate j)) w)

def firstLoss (V α B C R : ℝ) (d : ℕ) :=
  nextCost C (2*B*spatialFactor V α d 2) R

include q in
theorem gradient_difference (r : 0 < R) (c : 0 ≤ C) (b : 0 ≤ B)
    (u : ∀ y ∈ closedBall 0 R, Test y 2 (attenuate G α i) B f)
    (w : ∀ y ∈ closedBall 0 R, Test y 2 (attenuate G α i) B g)
    (s : ∀ y ∈ closedBall 0 R, |f y - g y| ≤ C * depthWeight G β a S i)
    (hx : x ∈ closedBall 0 (R/2)) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ firstLoss V α B C R d * depthWeight G (β/2) a S i := by
  have h : x ∈ closedBall 0 R := closedBall_subset_closedBall (half_le_self r.le) hx
  have l := factor_nonneg p v d 2
  have e := mul_nonneg q.le (Nat.cast_nonneg (α := ℝ) (S-G.dist a i))
  have y := derivative_step (f := f-g) (B := 2*B*spatialFactor V α d 2) r e c (by positivity)
    (fun z hz => ((u z (mem_closedBall_zero_iff.mpr hz)).smooth.sub
      (w z (mem_closedBall_zero_iff.mpr hz)).smooth).of_le (by simp))
    (fun z hz => by rw [Real.norm_eq_abs,Pi.sub_apply,← neg_mul]; exact s z (mem_closedBall_zero_iff.mpr hz))
    (fun z hz => by
      have t := root_sub (u z (mem_closedBall_zero_iff.mpr hz)) (w z (mem_closedBall_zero_iff.mpr hz))
      rw [two_mul]
      exact test_operator p geo v t)
    (mem_closedBall_zero_iff.mp hx)
  rw [fderiv_sub ((u _ h).smooth.differentiableAt (by simp))
    ((w _ h).smooth.differentiableAt (by simp))] at y
  apply y.trans_eq
  unfold firstLoss depthWeight
  congr 2
  ring

end KSVacuum.Perturbed.Variance.Roots
