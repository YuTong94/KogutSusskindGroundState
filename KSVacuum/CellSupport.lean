import KSVacuum.LocalLipschitz
import KSVacuum.TaperColumns

/-!
# Controlling a link near a nonzero cell value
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

theorem pixel_zero (hx : angle u ∉ cell p) : wrap d (pixel p) u = 0 := by
  by_cases hu : u ∈ patch d <;> simp [wrap,hu,halfDensity,pixel,hx]

theorem active (a : wrap d (pixel p) u ≠ 0) : u ∈ patch d ∧ angle u ∈ cell p := by
  refine ⟨by by_contra hu; exact a (by simp [wrap,hu]),by by_contra hx; exact a (pixel_zero hx)⟩

theorem cell_value (hu : u ∈ patch d) (hx : angle u ∈ cell p) :
    wrap d (pixel p) u = correction d u • (weight S:ℂ) := by
  rw [wrap,Set.indicator_of_mem hu,halfDensity,pixel,Set.indicator_of_mem hx]
  rfl

include hS in
theorem near_one (a : wrap d (pixel p) u ≠ 0) : gap u ≤ 3 * reach S := by
  obtain ⟨hu,ht⟩ := active a
  have e := rotate_gap (angle u)
  rw [rotate_angle hu.1] at e
  exact e.trans (mul_le_mul_of_nonneg_left (cell_radius hS ht) (by norm_num))

theorem gap_add (u z : SU2) : gap z ≤ gap u + ‖(u:Q)-z‖ := by
  rw [gap,gap,add_comm,norm_sub_rev (u:Q)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

include hS in
theorem zero_outside (h : LinkBox d) (hu : u ∈ patch d)
    (a : wrap d (pixel p) u = 0) : angle u ∉ cell p := by
  intro hx
  rw [cell_value hu hx] at a
  have hm := mesh_pos hS
  have hw : 0 < weight S := by unfold weight; positivity
  exact smul_ne_zero (correction_pos h hu).ne' (Complex.ofReal_ne_zero.mpr hw.ne') a

namespace Estimates

variable (k : Estimates d r C)

include hS k in
theorem near (a : wrap d (pixel p) u ≠ 0 ∨ wrap d (pixel p) z ≠ 0)
    (hs : 3 * reach S < r/2) (h : ‖(u:Q)-z‖ < r/2) :
    gap u < r ∧ gap z < r := by
  rcases a with a|a
  · have t := near_one hS a
    constructor <;> linarith only [t,hs,h,gap_add u z,k.pos]
  · have t := near_one hS a
    have q := gap_add z u
    rw [norm_sub_rev (z:Q)] at q
    constructor <;> linarith only [t,hs,h,q,k.pos]

include k in
theorem jac_change (hu : gap u < r) (hz : gap z < r)
    (a : wrap d (pixel p) u ≠ 0) (b : wrap d (pixel p) z ≠ 0) :
    ‖wrap d (pixel p) u - wrap d (pixel p) z‖ ≤
      C * ‖(u:Q)-z‖ * ‖wrap d (pixel p) u‖ := by
  rw [cell_value (k.contains u hu) (active a).2,cell_value (k.contains z hz) (active b).2,
    ← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (k.relative u z hu hz).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg k.nonneg (norm_nonneg _)))

end Estimates
end KSVacuum.Atlas
