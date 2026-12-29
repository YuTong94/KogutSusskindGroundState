import KSVacuum.RegularActionAngle

/-!
# Two products with the same value have matching angle sums up to second order
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Metric Finset Real

theorem defect_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ × ℍ, ‖z-1‖ ≤ 2 → ‖defect z‖ ≤ C * ‖z-1‖^2 := by
  have d := (defect_smooth 2).fderiv_right (m := 1) (by norm_num)
  obtain ⟨K,k⟩ := d.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (1:ℍ × ℍ) 2) (isCompact_closedBall _ _)
  refine ⟨K+1,by positivity,fun z e => ?_⟩
  have q := mem_closedBall_self (x := (1:ℍ × ℍ)) (norm_nonneg (z-1))
  have r : z ∈ closedBall (1:ℍ × ℍ) ‖z-1‖ := by simp [mem_closedBall,dist_eq_norm_sub]
  have h (x : ℍ × ℍ) (w : x ∈ closedBall (1:ℍ × ℍ) ‖z-1‖) :
      ‖fderiv ℝ defect x‖ ≤ (K+1) * ‖z-1‖ := by
    have v := k.norm_sub_le (closedBall_subset_closedBall e w) (closedBall_subset_closedBall e q)
    rw [derivative_zero,sub_zero] at v
    exact v.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (by rwa [mem_closedBall,dist_eq_norm_sub] at w) (by positivity) (by positivity))
  have t := (convex_closedBall (1:ℍ × ℍ) ‖z-1‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (defect_smooth 1).differentiable (by norm_num) x) h q r
  rw [show defect 1 = 0 from (at_one 1).1,sub_zero,mul_assoc,← sq] at t
  exact t

def errorCost := Classical.choose defect_quadratic

theorem errorCost_pos : 0 < errorCost := (Classical.choose_spec defect_quadratic).1

variable {g h f u : GroupQ} {R : ℝ} (a : dist g 1 ≤ R) (b : dist h 1 ≤ R)
  (c : dist f 1 ≤ R) (d : dist u 1 ≤ R)

include a b

theorem product_error :
    ‖angle (g*h) - angle g - angle h‖ ≤ errorCost * R^2 := by
  let z := (reprQ g,reprQ h)
  have t : ‖z - 1‖ = max (dist g 1) (dist h 1) := by
    rw [dist_repr,dist_repr,map_one,Prod.norm_def]
    rfl
  have e := (Classical.choose_spec defect_quadratic).2 z
    (by rw [t]; exact max_le (dist_max ..) (dist_max ..))
  have j : ‖z-1‖ ≤ R := by rw [t]; exact max_le a b
  have w : ‖defect z‖ ≤ errorCost * R^2 :=
    e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) j 2) errorCost_pos.le)
  change ‖cutoff (reprQ (g*h)) - cutoff (reprQ g) - cutoff (reprQ h)‖ ≤ _
  rw [map_mul]
  exact w

include c d in
theorem same_product (e : g*h = f*u) :
    ‖angle h - (angle u - angle g) - angle f‖ ≤ 2 * errorCost * R^2 := by
  have k := product_error c d
  rw [← e] at k
  rw [show angle h - (angle u - angle g) - angle f =
    (angle (g*h)-angle f-angle u) - (angle (g*h)-angle g-angle h) by abel]
  refine (norm_sub_le ..).trans ?_
  linarith only [k,product_error a b]

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
