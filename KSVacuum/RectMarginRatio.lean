import KSVacuum.RectMarginCorrection
import KSVacuum.CurvatureBudget
import KSVacuum.LogThreshold

/-!
# Choosing the single ratio before the small-spacing threshold
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Metric StarBlock Atlas.ArrayChart
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (w : Window k) {u y : P.Scalar → ℝ} {δ ε : ℝ}
open Real
variable {α A γ J B z ρ μ E H : ℝ}
variable (hz : 0 < z) (hρ : 0 < ρ) (hμ : 0 < μ) (hE : 0 ≤ E) (bB : 0 < B)
open Weak (η eta_pos)

def threshold (ρ z : ℝ) := ρ * z ^ η

theorem threshold_pos (hρ : 0 < ρ) (hz : 0 < z) : 0 < threshold ρ z := by
  unfold threshold
  positivity

theorem threshold_mul (hz : 0 < z) (ρ : ℝ) (k : ℕ) :
    threshold ρ (k*z) = (k:ℝ)^η * threshold ρ z := by
  rw [threshold,threshold,mul_rpow (Nat.cast_nonneg k) hz.le]
  ring

def RatioOK (k : ℕ) (E : ℝ) := curlRate k E * (k:ℝ)^η ≤ 1 / (6*π)

theorem ratio_ready (hE : 0 ≤ E) : ∀ᶠ k in atTop, RatioOK k E := by
  have d := tendsto_rpow_neg_atTop (show 0 < 1-η by unfold Weak.η; norm_num)
  have t : Tendsto (fun x : ℝ => E * x ^ (-(1-η))) atTop (𝓝 0) := by
    simpa only [mul_zero] using d.const_mul E
  have a := t.eventually (gt_mem_nhds (show (0:ℝ) < 1/(6*π) by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually a,eventually_gt_atTop (0:ℕ)] with k h p
  have hk : 0 < (k:ℝ) := by exact_mod_cast p
  refine le_trans ?_ (le_of_lt h)
  rw [curlRate,neg_sub,rpow_sub_one hk.ne']
  calc
    _ ≤ E * (k:ℝ) / (k:ℝ)^2 * (k:ℝ)^η := by
      gcongr; linarith [log_le_sub_one_of_pos hk]
    _ = _ := by field_simp

theorem RatioOK.spend (a : RatioOK k E) (hz : 0 < z) (hρ : 0 < ρ) :
    curlRate k E * threshold ρ (k*z) ≤ threshold ρ z / (6*π) := by
  rw [threshold_mul hz,← mul_assoc,div_eq_inv_mul,← one_div]
  exact mul_le_mul_of_nonneg_right a (threshold_pos hρ hz).le

end KSVacuum.Haar.Forest.Rect.Mesh
