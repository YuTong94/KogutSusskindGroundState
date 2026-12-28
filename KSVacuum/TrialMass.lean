import KSVacuum.GaussianTrial

/-!
# Mass retained by the cutoff at the fourth-root radius
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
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
local notation "γ" => covariance_range hn hm a.width_pos
local notation "M₀" => height m N


set_option maxHeartbeats 155000

include a in
theorem Room.second_moment :
    (∫ y, ‖y‖^2 ∂μ₀) ≤ s^2/2 := by
  have hs := a.pos
  refine (γ).energy.2.trans ?_
  refine (mul_le_mul_of_nonneg_right (label_count hn)
    (show 0 ≤ high N (s^4) by unfold high; positivity)).trans ?_
  have b : 375*(N:ℝ)^6*s ≤ 1/2 := by
    linarith only [a.simple 6 (by decide), a.t_small]
  have e : s^3 ≤ s^2 := pow_le_pow_of_le_one hs.le a.small (by decide)
  unfold high
  linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ s^3),e]

theorem bell_loss (hs : 0 < s) (y : Residual N) :
    s^2 ≤ s^2 * ‖bell hn s y‖^2 + ‖y‖^2 := by
  rcases le_or_gt ‖y‖ s with h|h
  · rw [bell,Atlas.interior,tilt_inside hn hs ((inverse_small hn y).trans h),Real.cos_zero,
      Complex.ofReal_one,norm_one,one_pow,mul_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (pow_le_pow_left₀ hs.le h.le 2).trans (le_add_of_nonneg_left (by positivity))

theorem Room.retained : 1/2 ≤ ‖a.seed‖^2 := by
  have t := integral_mono (μ := μ₀) (integrable_const (s^2))
    ((a.bell_int.const_mul (s^2)).add (γ).energy.1) (bell_loss a.pos)
  simp only [Pi.add_apply] at t
  rw [integral_const,probReal_univ,one_smul,integral_add (a.bell_int.const_mul (s^2))
    (γ).energy.1,integral_const_mul,← a.seed_mass] at t
  exact le_of_mul_le_mul_left (by linarith only [t,a.second_moment]) (pow_pos a.pos 2)

theorem Room.seed_bound : ‖a.seed‖^2 ≤ 1 := by
  rw [a.seed_mass]
  have h : ∀ y, ‖bell hn s y‖^2 ≤ 1 := by
    intro y
    have e := interior_range hn s y
    rw [bell,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact pow_le_one₀ e.1 e.2
  simpa using integral_mono a.bell_int (integrable_const 1) h

end KSVacuum.Physical.Slice
