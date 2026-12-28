import KSVacuum.SquareCompletion
import KSVacuum.ZeroPoint
import KSVacuum.WellPotential

/-!
# The exact oscillator form in tree logarithms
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

def line (i : Index N) : Residual N := B₀ hn (β₀ i)

def component (i : Index N) : Residual N →L[ℝ] ℝ :=
  (innerSL ℝ (β₀ i)).comp (coordinates hn).symm.toContinuousLinearEquiv.toContinuousLinearMap

def score (x : ℝ) (i : Index N) := (ω₀ i / x) • component hn hm i

theorem score_apply (x : ℝ) (i : Index N) (y : Residual N) :
    score hn hm x i y = (ω₀ i / x) * component hn hm i y := rfl

theorem omega_min (i : Index N) : 9/10 ≤ ω₀ i := by
  have a := squared_lower hn R₀ (by norm_num : (0:ℝ) ≤ 1) le_rfl i
  have b := freq_nonneg hn R₀ 1 i
  generalize ω₀ i = w at *
  nlinarith

theorem component_eq (i : Index N) (y : Residual N) :
    component hn hm i y = ⟪β₀ i,(coordinates hn).symm y⟫_ℝ := rfl

theorem read_line (i j : Index N) :
    component hn hm i (line hn hm j) = ⟪β₀ i,β₀ j⟫_ℝ := by
  rw [component_eq]
  change ⟪_,(coordinates hn).symm (coordinates hn _)⟫_ℝ = _
  rw [LinearEquiv.symm_apply_apply]

theorem score_line (x : ℝ) (i : Index N) :
    score hn hm x i (line hn hm i) = ω₀ i/x := by
  rw [score_apply,read_line,real_inner_self_eq_norm_sq,basis_norm]
  simp

def grad (f : Residual N → ℂ) (y : Residual N) :=
  ∑ i, ‖fderiv ℝ f y (line hn hm i)‖^2

def trap (x : ℝ) (y : Residual N) :=
  (1/2 * Hodge.stiffness R₀ 1 (field hn ((coordinates hn).symm y))) / x

def density (x : ℝ) (f : Residual N → ℂ) (y : Residual N) :=
  x/2 * grad hn hm f y + trap hn hm x y * ‖f y‖^2

def annihilate (x : ℝ) (f : Residual N → ℂ) (y : Residual N) :=
  ∑ i, ‖fderiv ℝ f y (line hn hm i) + score hn hm x i y • f y‖^2

theorem trap_eq (hx : 0 < x) (y : Residual N) :
    trap hn hm x y = x/2 * ∑ i, (score hn hm x i y)^2 := by
  rw [trap,diagonal hn R₀ zero_le_one,mul_sum,sum_div,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [score_apply,component_eq,real_inner_comm]
  field_simp

theorem density_eq (hx : 0 < x) (f : Residual N → ℂ) (y : Residual N) :
    density hn hm x f y = x/2 * ∑ i, (‖fderiv ℝ f y (line hn hm i)‖^2 +
      (score hn hm x i y)^2 * ‖f y‖^2) := by
  rw [density,grad,trap_eq hn hm hx,sum_add_distrib,mul_add,← sum_mul,mul_assoc]

end KSVacuum.Well
