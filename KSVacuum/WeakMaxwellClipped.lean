import KSVacuum.WeakMaxwellPrices

/-!
# The shortest logarithm and the smooth logarithm on arbitrarily long word pairs
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak

variable {u v : List ℍ} {d : ℝ}

theorem clipped_error (D : Tensor) (hu : skew u) (hv : skew v)
    (p : 0 ≤ d) (a : ∀ q ∈ u, ‖q‖ ≤ d) (b : ∀ q ∈ v, ‖q‖ ≤ d) :
    ‖D (clipped u) (clipped v) - D (angularLog (word u)) (angularLog (word v))‖ ≤
      ‖D‖ * wordCost u v ^ 3 * (cutPrice * d^3) := by
  have x : 0 ≤ wordCost u v := by unfold wordCost; positivity
  by_cases h : wordCost u v * d < clipped_agrees.choose
  · have q := clipped_agrees.choose_spec.2
    rw [q u hu d a ((mul_le_mul_of_nonneg_right (by unfold wordCost; linarith :
      (u.length:ℝ) ≤ wordCost u v) p).trans_lt h),q v hv d b
      ((mul_le_mul_of_nonneg_right (by unfold wordCost; linarith :
        (v.length:ℝ) ≤ wordCost u v) p).trans_lt h),sub_self,norm_zero]
    have := cutPrice_nonneg
    positivity
  have A := clipped_bounds.choose_spec.1
  have r := clipped_agrees.choose_spec.1
  have m := clipped_bounds.choose_spec.2 u hu
  have n := clipped_bounds.choose_spec.2 v hv
  have k : 2*clipped_bounds.choose^2 ≤ cutPrice * (wordCost u v*d)^3 := by
    calc
      _ = cutPrice * clipped_agrees.choose^3 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.le (le_of_not_gt h) _) cutPrice_nonneg
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ ‖D‖*clipped_bounds.choose*clipped_bounds.choose +
        ‖D‖*clipped_bounds.choose*clipped_bounds.choose :=
      add_le_add ((tensor_bound ..).trans (by gcongr; exact m.1; exact n.1))
        ((tensor_bound ..).trans (by gcongr; exact m.2; exact n.2))
    _ = ‖D‖ * (2*clipped_bounds.choose^2) := by ring
    _ ≤ ‖D‖ * (cutPrice * (wordCost u v*d)^3) := mul_le_mul_of_nonneg_left k (norm_nonneg _)
    _ = _ := by ring

variable {ι : Type} (t : Terms ι)

theorem bounded_summable (f : List ℍ → ℍ)
    (h : ∀ w : List ℍ, skew w → ‖f w‖ ≤ clipped_bounds.choose) :
    Summable (fun i => t.F i (f (t.u i)) (f (t.v i))) := by
  have A := clipped_bounds.choose_spec.1
  refine Summable.of_norm_bounded (t.moment.mul_right (clipped_bounds.choose^2)) fun i => ?_
  have e := h _ (t.left i)
  have k := h _ (t.right i)
  have p : 1 ≤ wordCost (t.u i) (t.v i) := by unfold wordCost; linarith
  refine (tensor_bound ..).trans ?_
  calc
    _ ≤ ‖t.F i‖ * clipped_bounds.choose * clipped_bounds.choose := by gcongr
    _ = ‖t.F i‖ * 1 * clipped_bounds.choose^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_le_pow₀ p) (norm_nonneg _)) (sq_nonneg _)

theorem eval_cutoff (p : 0 ≤ d) (b : t.bounded d) :
    |t.eval clipped - t.eval (angularLog ∘ word)| ≤ t.M * (cutPrice*d^3) := by
  have s := bounded_summable t clipped (fun w hw => (clipped_bounds.choose_spec.2 w hw).1)
  have h := bounded_summable t (angularLog ∘ word)
    (fun w hw => (clipped_bounds.choose_spec.2 w hw).2)
  rw [Terms.eval,Terms.eval,← s.tsum_sub h,← Real.norm_eq_abs,Terms.M,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (s.sub h).norm).trans ((s.sub h).norm.tsum_le_tsum
    (fun i => clipped_error _ (t.left i) (t.right i) p (b.1 i) (b.2 i)) (t.moment.mul_right _))

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
