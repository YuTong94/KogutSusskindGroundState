import KSVacuum.IsometricSlice

/-!
# Pointwise kinetic energy after multiplication by the Haar weight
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

open Well
variable {hn : 0 < N} {hm : 1 < m}

variable (a : Room hn hm d K C s)
local notation "δ" => Well.delta C N s
local notation "χ" => Atlas.interior hn s
local notation "L₀" => Well.line hn hm

variable {f : Residual N → ℂ} (b : Local hn s f) {U : Config N}
local notation "W₀" => weight (N := N) d

def flat (hn : 0 < N) (hm : 1 < m) (s : ℝ) (f : Residual N → ℂ) (z : Residual N) :=
  s^4/2 * Well.grad hn hm f z

theorem flat_nonneg : 0 ≤ flat hn hm s f z := mul_nonneg (by positivity)
  (sum_nonneg fun _ _ => sq_nonneg _)

theorem weighted_difference (h : LinkBox d) (hz : z ∈ Atlas.domain d N)
    (hf : ContDiff ℝ 1 f) (v : Residual N) :
    fderiv ℝ (W₀ • f) z v - W₀ z • fderiv ℝ f z v =
      fderiv ℝ W₀ z v • f z := by
  have p := ((weight_smooth h hz).differentiableAt (by simp)).hasFDerivAt
  rw [(p.smul (hf.differentiable (by simp) z).hasFDerivAt).fderiv]
  exact add_sub_cancel_left _ _

theorem weighted_sum (r : ℝ) (f : Residual N → ℂ) (z : Residual N) :
    (∑ i, ‖r • fderiv ℝ f z (L₀ i)‖^2) = r^2 * Well.grad hn hm f z := by
  simp only [Well.grad,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]

include a b in
theorem Room.jac_error (hz : ‖z‖ ≤ d/2) :
    |flat hn hm s (W₀ • f) z - W₀ z ^ 2 * flat hn hm s f z| ≤
    δ * (W₀ z ^ 2 * flat hn hm s f z) + 2*δ * (W₀ z ^ 2 * ‖f z‖^2) := by
  have e := sum_shift a.t_pos (a.t_small.trans (by norm_num))
    (fun j => W₀ z • fderiv ℝ f z (L₀ j)) (fun j => fderiv ℝ (W₀ • f) z (L₀ j))
  simp only [weighted_difference a.fixed.box (half_domain a.fixed.box hz) b.smooth,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at e
  simp only [← sum_mul,← mul_sum] at e
  have t := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ s^4/2)
  have u := mul_le_mul_of_nonneg_right (a.jac_cost hz) (sq_nonneg ‖f z‖)
  unfold flat
  rw [mul_left_comm (W₀ z^2) (s^4/2),← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ s^4/2)]
  apply le_of_mul_le_mul_left _ a.t_pos
  unfold Well.grad
  linarith only [t,u]

end KSVacuum.Physical.Slice
