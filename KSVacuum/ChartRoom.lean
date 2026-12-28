import KSVacuum.RadialDerivative

/-!
# A single polynomial condition for the direct single-well argument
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

structure Room (hn : 0 < N) (hm : 1 < m) (d K C s : ℝ) : Prop where
  fixed : Constants d K C
  large : 36 ≤ m
  pos : 0 < s
  fits : Fits (1000*C) m N s

namespace Room
variable (a : Room hn hm d K C s)
include a

theorem c_pos : 0 < C := lt_of_lt_of_le (by norm_num) a.fixed.bound

theorem t_pos : 0 < delta C N s := by
  have := a.c_pos
  have := a.pos
  unfold delta
  positivity

theorem estimates : Well.Window (1000 * delta C N s) (barrier N s) (height m N) := by
  rw [show 1000 * delta C N s = delta (1000*C) N s by unfold delta; ring]
  exact Well.window hn a.pos (by linarith [a.fixed.bound]) a.fits

theorem t_small : delta C N s ≤ 1/100000 := by linarith only [a.estimates.small]

theorem scale (j : ℕ) (hj : j ≤ 9) :
    C*(N:ℝ)^j*s ≤ delta C N s := by
  have p := a.c_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show (1:ℝ) ≤ N by exact_mod_cast hn) hj) p.le) a.pos.le

theorem cost (j : ℕ) (hj : j ≤ 9) :
    30000*K*(N:ℝ)^j*s ≤ delta C N s :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a.fixed.large
    (by positivity : 0 ≤ (N:ℝ)^j)) a.pos.le).trans (a.scale j hj)

theorem simple (j : ℕ) (hj : j ≤ 9) :
    30000*(N:ℝ)^j*s ≤ delta C N s := by
  have p := a.pos
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a.fixed.bound
    (by positivity : 0 ≤ (N:ℝ)^j)) p.le).trans (a.scale j hj)

theorem small : s ≤ 1 := by
  have h := a.simple 0 (by decide)
  rw [pow_zero,mul_one] at h
  linarith [a.t_small]

theorem ctrl : 1728*K*(N:ℝ)^5*s ≤ delta C N s := by
  have p := a.fixed.positive
  have q := a.pos
  linarith only [a.cost 5 (by decide),show 0 ≤ K*(N:ℝ)^5*s by positivity]

theorem small_patch : 16*(N:ℝ)^2*s < d/2 := by
  apply lt_of_mul_lt_mul_left _ a.c_pos.le
  linarith only [a.fixed.reach,(a.scale 2 (by decide)).trans a.t_small]

theorem inside {y : Residual N} (h : ‖(coordinates hn).symm y‖ ≤ 2*s) :
    ‖y‖ < d/2 := by
  apply (radius_estimate hn y).trans_lt
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*(N:ℝ)^2)).trans_lt
    (by linarith only [a.small_patch])

theorem local_domain {y : Residual N} (h : ‖(coordinates hn).symm y‖ ≤ 2*s) :
    y ∈ Atlas.domain d N := half_domain a.fixed.box (a.inside h).le

omit a in
theorem height_bound :
    Oscillator.vacuumEnergy hn (Plan.manuscript m hm N).2 1 + 1 ≤ height m N := by
  linarith only [Oscillator.vacuum_ceiling hn m hm,height_ge m hn,
    show (0:ℝ) ≤ (3+6*(m:ℝ))*N by positivity]

end Room
end KSVacuum.Physical.Slice
