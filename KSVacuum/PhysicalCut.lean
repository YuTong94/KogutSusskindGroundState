import KSVacuum.TrialCeiling
import KSVacuum.GeneratorCalculus

/-!
# Kinetic cost of multiplying by the inner cutoff on the full link space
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


theorem Room.cut_value (U : Config N) : η U = (cutoff hn s d U : ℂ) := by
  by_cases k : U ∈ region hn d
  · rw [a.extend_eq _ k,cutoff,indicator_of_mem k]
    rfl
  have t : ¬ fitted hn s U := fun e => k (a.within e)
  rw [a.extend_away _ t,cutoff,indicator_of_notMem k,Complex.ofReal_zero]

theorem Room.cut_weight (U : Config N) : ‖η U‖^2 ≤ 1 := by
  rw [a.cut_value,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact pow_le_one₀ (cutoff_range U).1 (cutoff_range U).2

theorem Room.cut_intensity (U : Config N) : s^4/2 * intensity hn η U ≤ 2*δ^2 := by
  by_cases k : fitted hn s U
  · have e := a.metric_error (bell_local hn a.pos) (a.within k) k
    have t : flat hn hm s (bell hn s) (coord hn U) ≤ δ^2 := by
      change s^4/2 * Well.grad hn hm (bell hn s) (coord hn U) ≤ _
      rw [bell_grad]
      exact a.cut_cost _
    linarith only [(abs_le.mp e).2,t,mul_le_mul_of_nonneg_left t a.t_pos.le,
      mul_le_mul_of_nonneg_right a.t_small (sq_nonneg δ),sq_nonneg δ]
  have h (i : Generator N) : D hn i η U = 0 := by rw [a.d_eq,a.direction_away _ _ k]
  simp only [intensity,h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sum_const_zero,mul_zero]
  positivity

include hp in
theorem Room.cut_product (U : Config N) :
    s^4/2 * intensity hn (η*p) U ≤ (1+δ) * (s^4/2 * intensity hn p U) + 4*δ*‖p U‖^2 := by
  let g := fun i => η U * D hn i p U
  have e := sum_shift a.t_pos (a.t_small.trans (by norm_num)) g
    (fun i => D hn i (η*p) U)
  have b : ∑ i, ‖D hn i (η*p) U - g i‖^2 = intensity hn η U * ‖p U‖^2 := by
    rw [intensity,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [D_mul (a.reg _ i) (hp i),add_apply,mul_apply,
      mul_apply,show g i = η U * D hn i p U from rfl,add_sub_cancel_right,norm_mul,mul_pow]
  have c : ∑ i, ‖g i‖^2 ≤ intensity hn p U := by
    apply sum_le_sum
    intro i _
    rw [show g i = η U * D hn i p U from rfl,norm_mul,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (a.cut_weight U)
  rw [b] at e
  have d := mul_le_mul_of_nonneg_left (le_abs_self
    (intensity hn (η*p) U - ∑ i, ‖g i‖^2)) a.t_pos.le
  have q : δ * intensity hn (η*p) U ≤
      (δ + δ^2) * intensity hn p U + 2*(intensity hn η U * ‖p U‖^2) := by
    have t := a.t_pos
    unfold intensity at d c e ⊢
    linarith only [e,d,mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ δ + δ^2)]
  apply le_of_mul_le_mul_left _ a.t_pos
  linarith only [mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ s^4/2),
    mul_le_mul_of_nonneg_right (a.cut_intensity U) (sq_nonneg ‖p U‖)]

end KSVacuum.Physical.Slice
