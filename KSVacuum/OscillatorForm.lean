import KSVacuum.ResidualModes

/-!
# Ground energy and the nonnegative remainder in the oscillator form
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

theorem direction_int (x : ℝ) (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) (i : Index N) :
    Integrable (fun y => ‖fderiv ℝ f y (line hn hm i) + score hn hm x i y • f y‖^2) := by
  have a := (h.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := line hn hm i))
  have b := (score hn hm x i).continuous.smul h.continuous
  have q : HasCompactSupport (fun y => fderiv ℝ f y (line hn hm i)) :=
    (k.fderiv ℝ).comp_left (g := fun M : Residual N →L[ℝ] ℂ => M (line hn hm i)) rfl
  have r : HasCompactSupport (fun y => score hn hm x i y • f y) :=
    k.smul_left (f := ⇑(score hn hm x i))
  exact ((a.add b).memLp_of_hasCompactSupport (q.add r)).norm.integrable_sq

theorem annihilate_int (x : ℝ) (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    Integrable (annihilate hn hm x f) :=
  integrable_finsetSum _ fun i _ => direction_int hn hm x h k i

theorem mode_int (x : ℝ) (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) (i : Index N) :
    Integrable (fun y => ‖fderiv ℝ f y (line hn hm i)‖^2 +
      (score hn hm x i y)^2 * ‖f y‖^2) :=
  (partial_int (line hn hm i) h k).add
    (product_int (W := fun y => (score hn hm x i y)^2) (by fun_prop) h.continuous k)

theorem density_int (hx : 0 < x) (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    Integrable (density hn hm x f) := by
  rw [show density hn hm x f = _ from funext (density_eq hn hm hx f)]
  exact (integrable_finsetSum _ (fun i _ => mode_int hn hm x h k i)).const_mul _

theorem square_identity (hx : 0 < x) (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    (∫ y, density hn hm x f y) =
      vacuumEnergy hn R₀ 1 * (∫ y, ‖f y‖^2) + x/2 * ∫ y, annihilate hn hm x f y := by
  simp_rw [density_eq hn hm hx,annihilate]
  rw [integral_const_mul,integral_finsetSum univ (fun i _ => mode_int hn hm x h k i),
    integral_finsetSum univ (fun i _ => direction_int hn hm x h k i),vacuumEnergy,
    sum_div,sum_mul,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← complete_square _ _ h k,score_line]
  field_simp
  ring

theorem oscillator_floor (hx : 0 < x) (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    vacuumEnergy hn R₀ 1 * (∫ y, ‖f y‖^2) ≤ ∫ y, density hn hm x f y := by
  rw [square_identity hn hm hx h k]
  exact le_add_of_nonneg_right (mul_nonneg (half_pos hx).le
    (integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _))

end KSVacuum.Well
