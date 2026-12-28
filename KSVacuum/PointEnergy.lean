import KSVacuum.WeightError

/-!
# Comparing the two energy densities on the chart
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 190000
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

theorem compare_scalar {e x y z p q r : ℝ} (he : 0 < e) (hs : e ≤ 1/100)
    (hz : 0 ≤ z) (hq : 0 ≤ q) (hr : 0 ≤ r) (h₁ : |x-y| ≤ 3*e*y)
    (h₂ : |y-z| ≤ e*z + 2*e*r) (h₃ : |p-q| ≤ e*q) :
    |(x+p)-(z+q)| ≤ 6*e*((z+q)+r) := by
  rw [show x+p-(z+q) = (x-y)+(y-z)+(p-q) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
  have u : y ≤ 4/3*z + r := by
    linarith only [(abs_le.mp h₂).2,mul_le_mul_of_nonneg_right hs hz,
      mul_le_mul_of_nonneg_right hs hr,hz,hr]
  linarith only [mul_le_mul_of_nonneg_left u he.le,mul_nonneg he.le hz,mul_nonneg he.le hq,
    mul_nonneg he.le hr]

theorem Room.metric_error (b : Local hn s f) (h : U ∈ region hn d)
    (k : fitted hn s U) :
    |s^4/2 * intensity hn (a.extend b) U - flat hn hm s f (coord hn U)| ≤
      3*δ * flat hn hm s f (coord hn U) := by
  have e : intensity hn (a.extend b) U = moved hn U (fderiv ℝ f (coord hn U)) := by
    exact sum_congr rfl fun i _ => by rw [a.d_eq b i,a.direction_eq b i h]
  rw [e,flat,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ s^4/2),
    mul_left_comm (3*δ)]
  exact mul_le_mul_of_nonneg_left (metric hn U hm a.fixed.log k a.t_pos
    (a.t_small.trans (by norm_num)) a.pos a.ctrl _) (by positivity)

theorem trap_nonneg : 0 ≤ Well.trap hn hm (s^4) z :=
  Well.G_nonneg hm N s _

theorem Room.point_energy (k : fitted hn s U) :
    |energy hn hm s (a.extend (a.dressed b)) U -
        push hn d (Well.density hn hm (s^4) f) U| ≤
      6*δ * (push hn d (Well.density hn hm (s^4) f) U + ‖a.extend (a.dressed b) U‖^2) := by
  obtain ⟨y,hy,hz⟩ := k
  have w := a.within (U := U) ⟨y,hy,hz⟩
  have v : coord hn U = y := by rw [coord,hy,a.fixed.box.log_exp (a.local_domain hz)]
  have p := a.metric_error (a.dressed b) w ⟨y,hy,hz⟩
  rw [v] at p
  rw [energy,push_eq hn a.fixed.box w,a.extend_eq _ w,v,Pi.smul_apply',norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  have d₁ : W₀ y ^ 2 * Well.density hn hm (s^4) f y =
      W₀ y ^ 2 * flat hn hm s f y + Well.trap hn hm (s^4) y * (W₀ y^2 * ‖f y‖^2) := by
    rw [Well.density,flat,mul_add,mul_left_comm (W₀ y^2) (Well.trap _ _ _ _)]
  rw [d₁]
  refine compare_scalar a.t_pos (a.t_small.trans (by norm_num))
    (mul_nonneg (sq_nonneg _) flat_nonneg) (mul_nonneg trap_nonneg (by positivity))
    (by positivity) p (a.jac_error b (a.inside hz).le) ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ W₀ y^2 * ‖f y‖^2),← mul_assoc δ]
  exact mul_le_mul_of_nonneg_right (a.potential hy hz) (by positivity)

end KSVacuum.Physical.Slice
