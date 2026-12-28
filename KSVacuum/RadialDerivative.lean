import KSVacuum.WeightField

/-!
# Localizing the wave at radius s
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 165000
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas MeasureTheory Set Metric Filter Topology
variable {d K C s t x : ℝ} {z : Residual N}

def sizeAt (s : ℝ) (z : Residual N) := ‖(coordinates hn).symm z‖^2 * (s^2)⁻¹

theorem cut_shape (hs : 0 < s) : Atlas.interior hn s = shape ∘ sizeAt hn s := by
  funext y
  rw [Function.comp_apply,shape,sizeAt,Atlas.interior,tilt]
  rw [show ∀ r : ℝ, (r-s^2)/(3*s^2) = (r*(s^2)⁻¹-1)/3 by
    intro r; field_simp]

theorem cut_smooth (s : ℝ) : ContDiff ℝ 1 (Atlas.interior hn s) :=
  (tilt_smooth hn s 1).cos

theorem cut_away (hs : 0 < s) (hz : 2*s < ‖(coordinates hn).symm z‖) :
    Atlas.interior hn s =ᶠ[𝓝 z] fun _ => 0 := by
  have a : Continuous (fun y => ‖(coordinates hn).symm y‖) :=
    (coordinates hn).symm.continuous_of_finiteDimensional.norm
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  exact cutoff_outside hn hs hy.le

theorem cut_compact (hs : 0 < s) : HasCompactSupport (Atlas.interior hn s) := by
  apply HasCompactSupport.intro (isCompact_closedBall 0 (8*(N:ℝ)^2*(2*s)))
  intro y hy
  rw [mem_closedBall_zero_iff] at hy
  apply cutoff_outside hn hs
  exact le_of_not_gt fun h => hy ((radius_estimate hn y).trans
    (mul_le_mul_of_nonneg_left h.le (by positivity)))

theorem size_diff (s : ℝ) (z : Residual N) : DifferentiableAt ℝ (sizeAt hn s) z := by
  let L := (coordinates hn).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact ((L.hasFDerivAt.norm_sq).mul_const ((s^2)⁻¹)).differentiableAt

theorem size_bound (hs : 0 < s) (hz : ‖(coordinates hn).symm z‖ ≤ 2*s) (v : Residual N) :
    ‖fderiv ℝ (sizeAt hn s) z v‖ ≤ 4/s * ‖v‖ := by
  let L := (coordinates hn).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have e := ((L.hasFDerivAt (x := z)).norm_sq.mul_const ((s^2)⁻¹)).fderiv
  change fderiv ℝ (sizeAt hn s) z = _ at e
  rw [e]
  change ‖(s^2)⁻¹ * ((2:ℕ) • ⟪L z,L v⟫_ℝ)‖ ≤ _
  rw [nsmul_eq_mul,Nat.cast_ofNat]
  rw [norm_mul,norm_mul,Real.norm_ofNat,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (s^2)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm (𝕜 := ℝ) (L z) (L v)).trans
      (mul_le_mul hz (inverse_small hn v) (norm_nonneg _) (by positivity)))
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (s^2)⁻¹)).trans_eq
  field_simp
  ring

theorem cut_bound (a : Constants d K C) (hs : 0 < s) (z v : Residual N) :
    ‖fderiv ℝ (Atlas.interior hn s) z v‖ ≤ 4*K/s * ‖v‖ := by
  have k := a.positive
  by_cases hz : ‖(coordinates hn).symm z‖ ≤ 2*s
  · have h : sizeAt hn s z ∈ Icc (0:ℝ) 4 := by
      rw [sizeAt,← div_eq_mul_inv]
      exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg ((coordinates hn).symm z)])⟩
    rw [cut_shape hn hs,fderiv_comp z (shape_smooth.differentiable (by norm_num) _)
      (size_diff hn s z),ContinuousLinearMap.comp_apply]
    refine ((fderiv ℝ shape _).le_opNorm _).trans ((mul_le_mul (a.radial _ h)
      (size_bound hn hs hz v) (norm_nonneg _) k.le).trans_eq ?_)
    ring
  rw [(cut_away hn hs (not_le.mp hz)).fderiv_eq,fderiv_const_apply]
  simp
  positivity

end KSVacuum.Physical.Slice
