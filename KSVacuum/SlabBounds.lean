import KSVacuum.SlabTransverse

/-!
# Bounds for the low and high parts without any lower bound on the time symbol
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

def low (q z : Triple) := if momentum q ^ 2 ≤ 1 then transverse q z else 0
def high (q z : Triple) := transverse q z - low q z

theorem low_contract (q z : Triple) : square (low q z) ≤ square (transverse q z) := by
  unfold low
  split
  · exact le_rfl
  simpa [square] using square_pos (transverse q z)

theorem split_bound (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (q z : Triple) :
    momentum q ^ 2 * square (low q z) + square (high q z) ≤
      2 * scale c * form c t q z := by
  have l := lower hc ht q (transverse q z) (transverse_dot _ _)
  rw [form_transverse] at l
  have a := mul_nonneg (scale_pos hc).le (form_pos hc ht q z)
  unfold high low
  split
  next e =>
    rw [sub_self,show square 0 = 0 by simp [square],add_zero]
    linarith only [l,mul_nonneg (sub_nonneg.mpr e) a]
  next e =>
    rw [sub_zero,show square 0 = 0 by simp [square],mul_zero,zero_add]
    apply le_of_mul_le_mul_left _ (show 0 < momentum q ^ 2 by linarith)
    linarith only [l,mul_nonneg (sub_nonneg.mpr (le_of_not_ge e)) a]

theorem inv_le_scale (hc : 0 < c) : c⁻¹ ≤ scale c := by
  unfold scale
  rw [div_eq_mul_inv]
  linarith [inv_pos.mpr hc]

theorem upper (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (q z : Triple) :
    form c t q z ≤ scale c * (square q * square z) := by
  rw [lagrange,form]
  have a := (stiffness_bounds hc (show 0 ≤ momentum q by unfold momentum; positivity)
    ht).2.trans (scale_c hc)
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ magnetic q z by unfold magnetic; positivity),
    mul_le_mul_of_nonneg_right (inv_le_scale hc)
      (show 0 ≤ electric q z by unfold electric; positivity),
    mul_nonneg (scale_pos hc).le (sq_nonneg ‖dot q z‖)]

theorem dot_bound (q z : Triple) : ‖dot q z‖^2 ≤ square q * square z := by
  rw [lagrange]
  exact (le_add_of_nonneg_right (by unfold electric; positivity)).trans
    (le_add_of_nonneg_right (by unfold magnetic; positivity))

end KSVacuum.Uneven.Slab
