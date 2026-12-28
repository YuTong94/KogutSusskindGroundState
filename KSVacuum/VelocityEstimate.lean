import KSVacuum.ResidualVelocity

/-!
# Pointwise stability of the fixed-link derivatives

The estimate is uniform over the original tree variables. Each
endpoint frame contributes at most N to the angular speed.
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

variable (U : Config N) (i : Generator N)

open Linear
variable {K s : ℝ}

theorem speed_size (v : Site) (j : Axis) :
    ‖left hn U i v j‖ + ‖right hn U i v j‖ ≤ 3 * (N:ℝ) := by
  have p : Periodic N (velocity hn U i) := twist_periodic hn _ _
  have b : totalMass N (velocity hn U i) = 1 := by
    rw [velocity,twist_mass,axis_norm,one_pow]
  have e (w : Site) : ‖drift hn U i w‖ ≤ N := by
    have t := primitive_bound hn p w
    rw [b,sqrt_one,mul_one] at t
    have u : drift hn U i w = (1/2:ℝ) • primitive hn (velocity hn U i) w := by
      simp only [drift,primitive,Linear.connector,Linear.line_smul,smul_add]
    rw [u,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith
  have d := pointwise_bound hn p v j
  rw [b,sqrt_one] at d
  rw [left,right,norm_neg]
  apply (add_le_add (norm_add_le _ _) (e _)).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith [e v,show (1:ℝ) ≤ N by exact_mod_cast hn]

theorem column_error (h : LogBound K) (e : Free N) (j : Fin 3) :
    ‖(motion hn U i - raw hn (based hn U) (axis i)) (e,j)‖ ≤
      6*K*N*Atlas.gap (Haar.fix hn U e) := by
  have a := h.tangent (repr_unit (Haar.fix hn U e))
    (speed_size hn U i (liftSite e.val.1) e.val.2)
    (left_right hn U i (liftSite e.val.1) e.val.2)
  apply (norm_le_pi_norm _ j).trans (a.trans _)
  change 2*K*(3*(N:ℝ))*Atlas.gap (Haar.fix hn U e) ≤ _
  exact le_of_eq (by ring)

theorem group_norm (z : Residual N) (e : Free N) : ‖Atlas.group z e‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun j =>
    PiLp.norm_apply_le z (e,j)

theorem radius_estimate (z : Residual N) :
    ‖z‖ ≤ 8 * (N:ℝ)^2 * ‖(coordinates hn).symm z‖ := by
  have k := (forward hn ((coordinates hn).symm z)).2
  change ‖coordinates hn ((coordinates hn).symm z)‖^2 ≤ _ at k
  rw [LinearEquiv.apply_symm_apply] at k
  apply le_of_sq_le_sq _ (by positivity)
  apply k.trans
  rw [mul_pow,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (50:ℝ) ≤ 8^2) (by positivity)) (by positivity)

include hn in
theorem label_count : (Fintype.card (Label N):ℝ) ≤ 6 * (N:ℝ)^2 := by
  rw [Fintype.card_prod,free_count hn,Fintype.card_fin]
  push_cast
  nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hn]

end KSVacuum.Physical.Slice
