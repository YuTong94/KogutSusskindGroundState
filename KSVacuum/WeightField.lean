import KSVacuum.SliceConstants

/-!
# The square-root Jacobian and its reciprocal in tree coordinates
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas MeasureTheory Set Metric Filter Topology
variable {d K C s t x : ℝ} {z : Residual N}

def gather (e : Free N) : Residual N →L[ℝ] Atlas.Color :=
  ContinuousLinearMap.pi fun i => PiLp.proj 2 (fun _ : Label N => ℝ) (e,i)

def sumLog (d : ℝ) (z : Residual N) := ∑ e, logLink d (gather e z)

def weight (d : ℝ) (z : Residual N) := Real.exp (sumLog d z / 2)

theorem weight_pos (d : ℝ) (z : Residual N) : 0 < weight d z := exp_pos _

theorem log_smooth (h : LinkBox d) (hz : z ∈ Atlas.domain d N) :
    ContDiffAt ℝ 1 (sumLog d) z := by
  apply ContDiffAt.sum
  intro e _
  have b : ContDiffAt ℝ 1 (logLink d) (gather e z) := h.log_smooth (domain_iff.mp hz e) 1
  exact b.comp z (gather e).contDiff.contDiffAt

theorem weight_smooth (h : LinkBox d) (hz : z ∈ Atlas.domain d N) :
    ContDiffAt ℝ 1 (weight d) z := ((log_smooth h hz).div_const 2).exp

theorem weight_eq (h : LinkBox d) (hz : z ∈ Atlas.domain d N) :
    weight d z = normalizeAt d (expArray z) := by
  rw [weight,sumLog,normalizeAt,sum_div,Real.exp_sum]
  refine prod_congr rfl fun e _ => ?_
  have a := domain_iff.mp hz e
  change exp (-Real.log (haarJac d (group z e)) / 2) = _
  rw [expArray,h.inverse _ a,neg_div,exp_neg,Real.exp_half,Real.exp_log (h.jac_pos a)]

theorem weight_law (h : LinkBox d) (hz : z ∈ Atlas.domain d N) :
    (residualJac d z).toReal * weight d z ^ 2 = 1 := by
  rw [weight_eq h hz,h.cancel hz]

include hn in
theorem sumLog_bound (h : Constants d K C) (hz : ‖z‖ ≤ d/2) (v : Residual N) :
    ‖fderiv ℝ (sumLog d) z v‖ ≤ 2*K*(N:ℝ)^2*‖v‖ := by
  have a (e : Free N) : ‖gather e z‖ ≤ d/2 := (group_norm z e).trans hz
  have D (e : Free N) : DifferentiableAt ℝ (logLink d) (gather e z) :=
    (h.box.log_smooth ((a e).trans_lt (half_lt_self h.box.pos)) 1).differentiableAt (by simp)
  have b := HasFDerivAt.fun_sum (u := univ) fun e _ =>
    (D e).hasFDerivAt.comp z (gather e).hasFDerivAt
  change HasFDerivAt (sumLog d) _ z at b
  rw [b.fderiv,_root_.sum_apply]
  have k := h.positive
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (K*‖v‖) (fun e _ => ?_)).trans ?_)
  · exact ((fderiv ℝ (logLink d) (gather e z)).le_opNorm _).trans
      (mul_le_mul (h.jac _ (a e)) (group_norm v e) (norm_nonneg _) k.le)
  · rw [card_univ,free_count hn,nsmul_eq_mul]
    push_cast
    have w : (N:ℝ)^2+1 ≤ 2*(N:ℝ)^2 := by nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
    exact (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ K*‖v‖)).trans_eq (by ring)

theorem half_domain (h : LinkBox d) (hz : ‖z‖ ≤ d/2) : z ∈ Atlas.domain d N :=
  domain_iff.mpr fun e => ((group_norm z e).trans hz).trans_lt (half_lt_self h.pos)

theorem weight_deriv (h : LinkBox d) (hz : z ∈ Atlas.domain d N) (v : Residual N) :
    fderiv ℝ (weight d) z v = weight d z * (fderiv ℝ (sumLog d) z v / 2) := by
  have p := (log_smooth h hz).differentiableAt (by simp)
  have e := (p.hasFDerivAt.mul_const ((2:ℝ)⁻¹)).exp
  unfold weight
  simp only [div_eq_mul_inv]
  rw [e.fderiv]
  change Real.exp (sumLog d z * 2⁻¹) * ((2:ℝ)⁻¹ * fderiv ℝ (sumLog d) z v) = _
  rw [mul_comm ((2:ℝ)⁻¹)]

include hn in
theorem weight_bound (h : Constants d K C) (hz : ‖z‖ ≤ d/2) (v : Residual N) :
    ‖fderiv ℝ (weight d) z v‖ ≤ weight d z * (K*(N:ℝ)^2*‖v‖) := by
  rw [weight_deriv h.box (half_domain h.box hz),norm_mul,
    Real.norm_eq_abs,abs_of_pos (weight_pos _ _),norm_div,Real.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _).le
  linarith only [sumLog_bound hn h hz v]

end KSVacuum.Physical.Slice
