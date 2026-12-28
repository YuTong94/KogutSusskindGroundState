import KSVacuum.TrialMass
import KSVacuum.SectorReduction

/-!
# Explicit upper bound on the physical ground energy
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


theorem trial_estimate {t w p q E M : ℝ} (h : 0 < t) (k : t ≤ 1/100000)
    (j : E+1 ≤ M) (b : 1 ≤ M) (u : 1/2 ≤ w)
    (l : |p-q| ≤ 6*t*(q+w)) (e : q ≤ E*w+t^2) :
    p ≤ (E+100*t*M)*w := by
  have hw : 0 ≤ w := by linarith
  have r : 1/2 ≤ M*w := by linarith only [mul_le_mul_of_nonneg_right b hw,u]
  have f : t^2 ≤ t*M*w := by
    linarith only [mul_le_mul_of_nonneg_left (show t ≤ M*w by linarith only [k,r]) h.le]
  have g : q+w ≤ 2*M*w := by
    linarith only [e, mul_le_mul_of_nonneg_right j hw,f,
      mul_le_mul_of_nonneg_right k (show 0 ≤ M*w by linarith only [r]),r]
  linarith only [(abs_le.mp l).2,e,f,
    mul_le_mul_of_nonneg_left g h.le, sq_nonneg t]

include a in
theorem Room.price : 100*δ*M₀ ≤ 1/1000 := by
  have e := a.estimates.accuracy
  unfold error at e
  linarith only [e]

theorem Room.seed_energy :
    form hn hm .full (s^4) 1 a.seed ≤ (E₀ + 100*δ*M₀)*‖a.seed‖^2 :=
  trial_estimate a.t_pos a.t_small Room.height_bound a.estimates.size a.retained
    (a.lift_form a.packet) a.packet_energy

abbrev Room.problem (hN : 2 ≤ N) :=
  physicalProblem hN hm a.width_pos zero_le_one

theorem Room.upper_level (hN : 2 ≤ N) : (a.problem hN).level 0 ≤ E₀ + 100*δ*M₀ := by
  rw [Room.problem,same_bottom]
  have h := a.seed_energy
  let p := fullProblem hN hm a.width_pos zero_le_one
  have q : p.level 0 * ‖a.seed‖^2 ≤ form hn hm .full (s^4) 1 a.seed :=
    p.lower (n := 0) (w := a.seed) (by intro i hi; omega)
  exact le_of_mul_le_mul_right (q.trans h) (lt_of_lt_of_le (by norm_num) a.retained)

end KSVacuum.Physical.Slice
