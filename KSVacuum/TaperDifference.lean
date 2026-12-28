import KSVacuum.CellSupport

/-!
# Two-point bound without a global bound on the height of the cell indicator
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas

variable {d : ℝ} {f g : Color → ℂ}
open Initialization Initialization.Cells
variable {S : ℕ} (hS : 2 ≤ S)
open Physical.Tensor
set_option maxRecDepth 5000

variable {r C v : ℝ} {p : Cell S} {u z : SU2}

theorem scale_change {a b : ℂ} {s t D : ℝ} (h : |s-t| ≤ D)
    (hs : |s| ≤ 1) (ha : a = 0 → s = 0) (hb : b = 0 → t = 0)
    (k : a ≠ 0 → b ≠ 0 → ‖a-b‖ ≤ D * ‖a‖) :
    ‖s • a - t • b‖ ≤ D * (‖a‖ + ‖b‖) := by
  by_cases e : a = 0
  · rw [ha e,zero_sub,abs_neg] at h
    rw [e,smul_zero,norm_zero,zero_add,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  by_cases e' : b = 0
  · rw [hb e',sub_zero] at h
    rw [e',smul_zero,norm_zero,add_zero,sub_zero,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s • b) _).trans
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_add]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hs).trans (k e e'))
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

def fadedValue (d v : ℝ) (p : Cell S) (z : SU2) :=
  ramp v p (angle z) • wrap d (pixel p) z

include hS in
theorem point_change (h : LinkBox d) (k : Estimates d r C)
    (hs : 3*reach S < r/2) (hv : 0 < v) (hv' : v ≤ 1) (p : Cell S)
    (ht : ‖(u:Q)-z‖ < r/2) :
    ‖fadedValue d v p u - fadedValue d v p z‖ ≤
      (C*‖(u:Q)-z‖/v)*(‖wrap d (pixel p) u‖ + ‖wrap d (pixel p) z‖) := by
  by_cases e : wrap d (pixel p) u ≠ 0 ∨ wrap d (pixel p) z ≠ 0
  · obtain ⟨a,b⟩ := k.near hS e hs ht
    apply scale_change
    · exact (ramp_lip hv p _ _).trans (div_le_div_of_nonneg_right
        (k.angle_bound u z a b) hv.le)
    · rw [abs_of_nonneg (ramp_mem _ _ _).1]
      exact (ramp_mem _ _ _).2
    · exact fun hu => ramp_zero hv (zero_outside hS h (k.contains _ a) hu)
    · exact fun hz => ramp_zero hv (zero_outside hS h (k.contains _ b) hz)
    intro hu hz
    apply (k.jac_change a b hu hz).trans
    exact mul_le_mul_of_nonneg_right (le_div_self (mul_nonneg k.nonneg (norm_nonneg _))
      hv hv') (norm_nonneg _)
  push Not at e
  simp [fadedValue,e.1,e.2]

end KSVacuum.Atlas
