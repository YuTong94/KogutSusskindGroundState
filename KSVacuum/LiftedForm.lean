import KSVacuum.PointEnergy

/-!
# An integrated two-sided form comparison for every localized C¹ wave
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 180000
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

open Test

include b in
theorem density_off (hz : 2*s < ‖(coordinates hn).symm z‖) :
    Well.density hn hm (s^4) f z = 0 := by
  simp [Well.density,Well.grad,b.away _ hz,b.deriv_zero hz]

include a b in
theorem density_meas : Measurable (Well.density hn hm (s^4) f) := by
  have h := a.pos
  have k : Continuous (Well.trap hn hm (s^4)) := by
    rw [show Well.trap hn hm (s^4) = _ from funext (Well.trap_eq hn hm (by positivity : 0 < s^4))]
    apply Continuous.mul continuous_const
    refine continuous_finsetSum (f := fun i y => (score hn hm (s^4) i y)^2) Finset.univ ?_
    intro i _
    fun_prop
  exact ((continuous_const.mul (Well.grad_cont hn hm b.smooth)).add
    (k.mul (b.smooth.continuous.norm.pow 2))).measurable

include a b in
theorem density_outside (y : Residual N) (hy : y ∉ Atlas.domain d N) :
    Well.density hn hm (s^4) f y = 0 :=
  density_off b (lt_of_not_ge fun e => hy (a.local_domain e))

theorem Room.all_points (U : Config N) :
    |energy hn hm s (a.extend (a.dressed b)) U -
        push hn d (Well.density hn hm (s^4) f) U| ≤
      6*δ * (push hn d (Well.density hn hm (s^4) f) U + ‖a.extend (a.dressed b) U‖^2) := by
  by_cases p : fitted hn s U
  · exact a.point_energy b p
  have c : push hn d (Well.density hn hm (s^4) f) U = 0 := by
    by_cases h : U ∈ region hn d
    · rw [push_eq hn a.fixed.box h,density_off b (unfit p h),mul_zero]
    exact indicator_of_notMem (show Haar.fix hn U ∉ Atlas.chart d N from h) _
  have q (i : Generator N) : D hn i (a.extend (a.dressed b)) U = 0 := by
    rw [a.d_eq,a.direction_away _ _ p]
  simp [energy,intensity,q,c,a.extend_away (a.dressed b) p]

theorem Room.lift_form :
    |form hn hm .full (s^4) 1 (a.lift b) - ∫ y, Well.density hn hm (s^4) f y| ≤
      6*δ * ((∫ y, Well.density hn hm (s^4) f y) + ‖a.lift b‖^2) := by
  let u := a.extend (a.dressed b)
  have m := density_meas a b
  have h := a.pos
  have p := push_int hn a.fixed.box m (Well.density_int hn hm (by positivity) b.smooth b.compact)
  have e := energy_int hn hm s u
  have t := (abs_integral_le_integral_abs).trans (integral_mono
    (e.sub' p).abs ((p.add (test_int u)).const_mul (6*δ)) (a.all_points b))
  have r : (a.lift b).val = wave N u := rfl
  have q := energy_eq hn hm s (a.lift b) (a.reg (a.dressed b)) r
  simp only [Pi.add_apply] at t
  change (∫ V, energy hn hm s u V ∂law N) = _ at q
  rw [integral_sub e p,integral_const_mul,integral_add p (test_int u),q,
    push_integral hn a.fixed.box m (density_outside a b),test_mass] at t
  exact t

end KSVacuum.Physical.Slice
