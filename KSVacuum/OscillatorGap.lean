import KSVacuum.CorrelatedGap

/-!
# A rank-one lower bound on the actual oscillator

No spectral hypothesis on the continuum oscillator is needed. The
rank-one term is exactly its overlap with the sampled Gaussian.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped InnerProductSpace
namespace KSVacuum.Well
open Initialization Oscillator

variable {N m : ℕ} (hn : 0 < N) (hm : 1 < m) {x l u : ℝ} {f : Residual N → ℂ}

local notation "R₀" => Sigma.snd (Plan.manuscript m hm N)
local notation "β₀" => basis hn R₀ 1
local notation "ω₀" => freq hn R₀ 1

variable (r : Range (covariance hn hm x) l u)

def overlap (f : Residual N → ℂ) := ∫ y, r.amplitude y • f y

theorem oscillator_gap (hx : 0 < x) (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    (vacuumEnergy hn R₀ 1 + 18/25) * (∫ y, ‖f y‖^2) ≤
      (∫ y, density hn hm x f y) + 18/25 * ‖overlap hn hm r f‖^2 := by
  let g := r.amplitude⁻¹ • f
  have hg : ContDiff ℝ 1 g :=
    ((amplitude_smooth hn hm r).inv (fun y => (r.amplitude_pos y).ne')).smul h
  have kg : HasCompactSupport g := k.smul_left
  have e : r.amplitude • g = f := by
    ext y
    simp only [Pi.smul_apply',g,Pi.inv_apply,smul_inv_smul₀ (r.amplitude_pos y).ne']
  have o : overlap hn hm r f = ∫ y, g y ∂Initialization.normal (covariance hn hm x) := by
    rw [amplitude_integral hn hm r,overlap]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      rw [← e]
      simp only [Pi.smul_apply',sq,mul_smul]
  have u := vacuum_energy hn hm r hx hg kg
  have n := vacuum_norm hn hm r g
  rw [e] at u n
  rw [o,n,u]
  linarith only [normal_gap hn hm r hx hg kg]

theorem orthogonal_gap (hx : 0 < x) (h : ContDiff ℝ 1 f) (k : HasCompactSupport f)
    (hz : overlap hn hm r f = 0) :
    (vacuumEnergy hn R₀ 1 + 18/25) * (∫ y, ‖f y‖^2) ≤ ∫ y, density hn hm x f y := by
  simpa [hz] using oscillator_gap hn hm r hx h k

end KSVacuum.Well
