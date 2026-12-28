import KSVacuum.LiftedForm
import KSVacuum.OscillatorGap
import KSVacuum.DigitTail

/-!
# The cutoff correlated Gaussian in the original kinetic domain
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 120000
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


local notation "E₀" => Oscillator.vacuumEnergy hn (Sigma.snd (Plan.manuscript m hm N)) 1
local notation "μ₀" => Initialization.normal (covariance hn hm (s^4))


def bell (hn : 0 < N) (s : ℝ) (y : Residual N) : ℂ := Atlas.interior hn s y

theorem bell_local (hn : 0 < N) (hs : 0 < s) : Local hn s (bell hn s) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (cut_smooth hn s),fun y hy => ?_⟩
  simp [bell,cutoff_outside hn hs hy.le]

theorem bell_grad (hm : 1 < m) (y : Residual N) :
    Well.grad hn hm (bell hn s) y = ∑ i, (fderiv ℝ χ y (L₀ i))^2 := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp y
    (((cut_smooth hn s).differentiable one_ne_zero y).hasFDerivAt)
  change HasFDerivAt (bell hn s) _ y at h
  simp only [Well.grad,h.fderiv,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

include a in
theorem Room.width_pos : 0 < s^4 := pow_pos a.pos _

local notation "γ" => covariance_range hn hm a.width_pos

theorem Room.packet : Local hn s ((γ).amplitude • bell hn s) := by
  have t := bell_local hn a.pos
  exact ⟨(Well.amplitude_smooth hn hm γ).smul t.smooth,
    fun y h => by rw [Pi.smul_apply',t.away y h,smul_zero]⟩

def Room.seed := a.lift a.packet

theorem Room.seed_mass :
    ‖a.seed‖^2 = ∫ y, ‖bell hn s y‖^2 ∂μ₀ :=
  (a.lift_norm a.packet).trans (vacuum_norm hn hm γ _)

include a in
theorem Room.bell_int :
    Integrable (fun y => ‖bell hn s y‖^2) μ₀ := by
  have h := bell_local hn a.pos
  exact (h.smooth.continuous.memLp_of_hasCompactSupport h.compact).norm.integrable_sq

theorem Room.packet_energy :
    (∫ y, Well.density hn hm (s^4) ((γ).amplitude • bell hn s) y) ≤
      E₀ * ‖a.seed‖^2 + δ^2 := by
  have h := bell_local hn a.pos
  rw [vacuum_energy hn hm γ a.width_pos h.smooth h.compact,a.seed_mass]
  refine add_le_add le_rfl ?_
  rw [← integral_const_mul]
  have t := integral_mono ((Well.grad_int hn hm μ₀ h.smooth h.compact).const_mul (s^4/2))
    (integrable_const (δ^2)) (fun y => show s^4/2 * Well.grad hn hm (bell hn s) y ≤ δ^2 by
      rw [bell_grad]
      exact a.cut_cost y)
  simpa using t

end KSVacuum.Physical.Slice
