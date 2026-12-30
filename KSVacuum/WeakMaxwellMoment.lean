import KSVacuum.WeakMaxwellPath
import KSVacuum.WeakMaxwellPrices

/-!
# Third length moment from the exponentially weighted cover matrix
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow

variable (A : Index → ℍ) (u v : Energy.Lattice) (e : Index) (i : Fin 3)

theorem route_moment {γ : ℝ} (p : 0 < γ) (f : Index) :
    wordCost (route A v e) (route A v f) ^ 3 ≤
      lengthPrice γ * exp (γ * max (rootDist v e) (rootDist v f)) := by
  let m := max (rootDist v e) (rootDist v f)
  have t : 0 ≤ m := le_max_of_le_left (root_nonneg _ _)
  have q : wordCost (route A v e) (route A v f) ≤ 8*(1+m) := by
    unfold wordCost m
    linarith only [route_dist A v e,route_dist A v f,
      le_max_left (rootDist v e) (rootDist v f),le_max_right (rootDist v e) (rootDist v f)]
  have h : m ≤ 3/γ * exp (γ/3*m) := by
    calc
      m = 3/γ * (γ/3*m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_trans (by linarith) (Real.add_one_le_exp (γ/3*m))) (by positivity)
  have k : 8*(1+m) ≤ 8*(1+3/γ)*exp (γ/3*m) := by
    linarith only [h,Real.one_le_exp (show 0 ≤ γ/3*m by positivity)]
  refine (pow_le_pow_left₀ (by unfold wordCost; positivity) (q.trans k) 3).trans_eq ?_
  rw [mul_pow,← Real.exp_natCast_mul,show ((3:ℕ):ℝ)*(γ/3*m) = γ*m by ring,
    lengthPrice,abs_of_pos p]

/-- Real colour component of the complex cell kernel, extended by zero on scalars. -/
def tensorAt (a : Fin 3) (c : ℂ) : Weak.Tensor :=
  (coord a).smulRight (c.re • coord a)

theorem tensorAt_apply (a : Fin 3) (c : ℂ) (x y : ℍ) :
    tensorAt a c x y = coord a x * (coord a y * c.re) := by
  change coord a x * (c.re * coord a y) = _
  rw [mul_comm c.re]

theorem tensorAt_le (a : Fin 3) (c : ℂ) : ‖tensorAt a c‖ ≤ ‖c‖ := by
  have t : ‖coord a‖ ≤ 1 :=
    (coord a).opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact coord_bound _ _)
  rw [tensorAt,ContinuousLinearMap.norm_smulRight_apply,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ 1 * (‖c‖ * 1) := by gcongr; exact Complex.abs_re_le_norm _
    _ = _ := by ring

theorem weighted_moment {γ : ℝ} (p : 0 < γ) (a : Fin 3) (M : Matrix Index Index ℂ)
    (w : Index × Index) :
    ‖tensorAt a (M w.1 w.2)‖ * wordCost (route A v w.1) (route A v w.2) ^ 3 ≤
      lengthPrice γ * weightedEntries v γ M w := by
  refine (mul_le_mul (tensorAt_le _ _) (route_moment A v w.1 p w.2)
    (by unfold wordCost; positivity) (norm_nonneg _)).trans_eq ?_
  unfold weightedEntries
  ring

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
