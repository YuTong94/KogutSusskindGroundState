import KSVacuum.MicroHeatTheta

/-!
# Poisson summation for the angular derivative, with the prefactor retained
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Complex (I)

def dualFactor (a x : ℝ) : ℂ :=
  1 / (-I * imaginaryTime a) ^ (1 / 2 : ℂ) *
    Complex.exp (-π * I * (-(x:ℂ)) ^ 2 / imaginaryTime a) / imaginaryTime a

def dualTerm (a x : ℝ) (n : ℤ) :=
  let z := -(x:ℂ) / imaginaryTime a
  let τ := -1 / imaginaryTime a
  jacobiTheta₂'_term n z τ - 2 * π * I * (-(x:ℂ)) * jacobiTheta₂_term n z τ

theorem dual_time (a : ℝ) : -1 / imaginaryTime a = imaginaryTime a⁻¹ := by
  simp [imaginaryTime,div_eq_mul_inv,Complex.inv_I,mul_comm]

theorem dual_power {a : ℝ} (ha : 0 < a) :
    (-I * imaginaryTime a) ^ (1 / 2 : ℂ) = (√a : ℝ) := by
  have b : -I * imaginaryTime a = a := by
    rw [imaginaryTime,mul_left_comm,neg_mul,Complex.I_mul_I,neg_neg,mul_one]
  rw [b,sqrt_eq_rpow,Complex.ofReal_cpow ha.le]
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]

theorem dual_exp {a : ℝ} (ha : 0 < a) (x : ℝ) (n : ℤ) :
    Complex.exp (-π * I * (-(x:ℂ)) ^ 2 / imaginaryTime a) *
      jacobiTheta₂_term n (-(x:ℂ) / imaginaryTime a) (-1/imaginaryTime a) =
    (exp (-π / a * (x+n:ℝ)^2) : ℝ) := by
  rw [jacobiTheta₂_term,← Complex.exp_add,Complex.ofReal_exp]
  congr 1
  unfold imaginaryTime
  push_cast
  have c : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  ring

theorem dual_summand {a : ℝ} (ha : 0 < a) (x : ℝ) (n : ℤ) :
    dualFactor a x * dualTerm a x n =
      (2*π / (a*√a) * (x+n:ℝ) * exp (-π/a * (x+n:ℝ)^2) : ℝ) := by
  rw [dualFactor,dual_power ha,Complex.ofReal_mul,← dual_exp ha]
  unfold dualTerm
  simp only [jacobiTheta₂'_term,imaginaryTime]
  push_cast
  have c : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have d : ((√a:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr ha).ne'
  field_simp
  ring

theorem theta_dual {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasSum (fun n : ℤ => 2*π / (a*√a) * (x+n:ℝ) * exp (-π/a * (x+n:ℝ)^2))
      (jacobiTheta₂' (-(x:ℂ)) (imaginaryTime a)).re := by
  have e : 0 < (-1/imaginaryTime a).im := by
    rw [dual_time,imaginaryTime_im]; positivity
  let z := -(x:ℂ) / imaginaryTime a
  have h := ((hasSum_jacobiTheta₂'_term z e).sub
    ((hasSum_jacobiTheta₂_term z e).mul_left (2*π*I*(-(x:ℂ))))).mul_left (dualFactor a x)
  rw [jacobiTheta₂'_functional_equation]
  refine (Complex.hasSum_re h).congr_fun fun n => ?_
  exact (congrArg Complex.re (dual_summand ha x n)).symm

end KSVacuum.Physical.PW.Micro
