import KSVacuum.PhysicalCut

/-!
# Localization inequality with the lost mass charged to the potential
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

open Test
variable {p : Functions N} (hp : ∀ i, Reg hn i p)
local notation "η" => a.extend (bell_local hn a.pos)


theorem Room.cut_field (p : Functions N) (U : Config N) :
    Well.P hm N s (field hn U) * ‖(η*p) U‖^2 +
        M₀*(‖p U‖^2 - ‖(η*p) U‖^2) ≤
      Well.P hm N s (field hn U) * ‖p U‖^2 := by
  by_cases h : cutoff hn s d U = 1
  · simp only [mul_apply,a.cut_value,h,Complex.ofReal_one,one_mul,sub_self,
      mul_zero,add_zero,le_refl]
  have k : M₀ ≤ Well.P hm N s (field hn U) := by
    linarith only [a.barrier h,a.estimates.floor,a.estimates.size]
  have e : ‖(η*p) U‖^2 ≤ ‖p U‖^2 := by
    rw [mul_apply,norm_mul,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (a.cut_weight U)
  linarith only [mul_le_mul_of_nonneg_right k (sub_nonneg.mpr e)]

include hp in
theorem Room.cut_point (U : Config N) :
    energy hn hm s (η*p) U + M₀*(‖p U‖^2 - ‖(η*p) U‖^2) ≤
      (1+δ)*energy hn hm s p U + 4*δ*‖p U‖^2 := by
  unfold energy
  linarith only [a.cut_field p U,a.cut_product hp U,mul_nonneg a.t_pos.le
    (mul_nonneg (potential_nonneg hn hm s U) (sq_nonneg ‖p U‖))]

include hp in
theorem Room.cut_form {j : Sector} (v : States hn j) (w : States hn .full)
    (h : v.val = wave N p) (e : w.val = wave N (η*p)) :
    form hn hm .full (s^4) 1 w + M₀*(‖v‖^2 - ‖w‖^2) ≤
      (1+δ)*form hn hm j (s^4) 1 v + 4*δ*‖v‖^2 := by
  have r := energy_int hn hm s p
  have g := energy_int hn hm s (η*p)
  have t := integral_mono (g.add (((test_int p).sub' (test_int (η*p))).const_mul M₀))
    ((r.const_mul (1+δ)).add ((test_int p).const_mul (4*δ))) (a.cut_point hp)
  simp only [Pi.add_apply] at t
  rw [integral_add g (((test_int p).sub' (test_int (η*p))).const_mul M₀),
    integral_add (r.const_mul (1+δ)) ((test_int p).const_mul (4*δ)),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub (test_int p) (test_int (η*p)),test_mass,test_mass,← h,← e,
    energy_eq hn hm s v hp h, energy_eq hn hm s w (fun i => (a.reg _ i).mul (hp i)) e] at t
  exact t

end KSVacuum.Physical.Slice
