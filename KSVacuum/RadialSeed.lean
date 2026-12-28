import KSVacuum.PacketDistance
import KSVacuum.GroundExponent
import KSVacuum.WellSeed

/-!
# The smooth radial partition at the starting coupling
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas
open Initialization Initialization.Cells Haar
set_option maxRecDepth 6000

variable {S N : ℕ} (hn : 0 < N) (hS : 2 ≤ S) (hN : N ≤ S)

open Real Physical.Ramp
variable {X s : ℝ}

def tilt (s : ℝ) (z : Residual N) :=
  π/2 * Real.smoothTransition ((‖(coordinates hn).symm z‖^2 - s^2) / (3*s^2))

def interior (s : ℝ) (z : Residual N) := Real.cos (tilt hn s z)
def exterior (s : ℝ) (z : Residual N) := Real.sin (tilt hn s z)

theorem tilt_smooth (s : ℝ) (n : ℕ) : ContDiff ℝ n (tilt hn s) := by
  have k : ContDiff ℝ n (fun z => ‖(coordinates hn).symm z‖^2) :=
    (contDiff_norm_sq ℝ).comp (coordinates hn).symm.toContinuousLinearEquiv.contDiff
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((k.sub contDiff_const).div_const _))

theorem partition (s : ℝ) (z : Residual N) :
    interior hn s z ^ 2 + exterior hn s z ^ 2 = 1 := cos_sq_add_sin_sq _

theorem interior_range (s : ℝ) (z : Residual N) : interior hn s z ∈ Icc (0:ℝ) 1 := by
  refine ⟨cos_nonneg_of_mem_Icc ⟨?_,?_⟩,cos_le_one _⟩
  · exact (neg_nonpos.mpr (by positivity)).trans
      (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))
  · exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)

theorem tilt_inside (hs : 0 < s) {z : Residual N} (hz : ‖(coordinates hn).symm z‖ ≤ s) :
    tilt hn s z = 0 := by
  have t := sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  rw [tilt,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg t
    (by positivity)),mul_zero]

theorem cutoff_outside (hs : 0 < s) {z : Residual N} (hz : 2*s ≤ ‖(coordinates hn).symm z‖) :
    interior hn s z = 0 := by
  have t : 1 ≤ (‖(coordinates hn).symm z‖^2 - s^2) / (3*s^2) :=
    (one_le_div (by positivity)).mpr (by nlinarith)
  rw [interior,tilt,Real.smoothTransition.one_of_one_le t,mul_one,cos_pi_div_two]

theorem inverse_small (z : Residual N) : ‖(coordinates hn).symm z‖ ≤ ‖z‖ := by
  have h := (Initialization.forward hn ((coordinates hn).symm z)).1
  change _ ≤ ‖coordinates hn ((coordinates hn).symm z)‖^2 at h
  rw [(coordinates hn).apply_symm_apply] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

def radial {R : ℝ} (hs : 0 < s) (hr : 2*R ≤ s) : Window N R where
  cut := interior hn s
  meas := (Real.continuous_cos.comp (tilt_smooth hn s 0).continuous).measurable
  bound := interior_range hn s
  center z hz := by
    rw [interior,tilt_inside hn hs ((inverse_small hn z).trans (hz.trans hr)),cos_zero]

include hS in
theorem bulk_inside (hX : 0 < X) (h : 16*(1+X)/X ≤ S) :
    2*bulk S ≤ Well.radius (initial X S) := by
  have a : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have b := zero_lt_one.trans_le a
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Well.radius_pos (initial_range hX hS).1).le
  rw [Well.radius_pow (initial_range hX hS).1,initial,bulk]
  have t := h.trans (le_self_pow₀ a (by decide : (64:ℕ) ≠ 0))
  field_simp at t ⊢
  linarith

end KSVacuum.Atlas
