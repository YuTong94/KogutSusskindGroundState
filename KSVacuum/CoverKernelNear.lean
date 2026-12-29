import KSVacuum.CoverKernelNeumann
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Absolute convergence and integration of the near-identity logarithm
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {t : ℝ}

open MeasureTheory intervalIntegral

def coefficient (n : ℕ) : ℝ := (-1)^n / (n+1 : ℝ)

def correction (A : X → X → ℝ) := comp (integrate (neumann A)) A

theorem coefficient_mass (c : 0 ≤ C) (h : C < 1) :
    Mass (fun n => |coefficient n| * C^n) (1-C)⁻¹ := by
  refine (geometric_bill c h (Set.right_mem_Icc.mpr zero_le_one)).mono
    (fun n => by positivity) (fun n => ?_)
  rw [coefficient,abs_div,abs_of_pos (by positivity : (0:ℝ) < n+1)]
  exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) (by simp)) (pow_nonneg c _)

theorem coefficient_integral (n : ℕ) :
    (∫ t in (0:ℝ)..1, (-t)^n) = coefficient n := by
  rw [show (fun t : ℝ => (-t)^n) = (fun t : ℝ => (-1)^n * t^n) by
    funext t; rw [← mul_pow,neg_one_mul]]
  rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,coefficient]
  ring

namespace Rows
variable (a : Rows G α C A) (h : C < 1)
include a h

theorem integrated_neumann : integrate (neumann A) = series A coefficient := by
  ext x y
  let F (t : ℝ) (n : ℕ) := (-t)^n * power A n x y
  have m (t : ℝ) (v : t ∈ Set.Icc (0:ℝ) 1) : Mass (fun n => |F t n|) (1-C)⁻¹ := by
    refine (geometric_bill a.pos h v).mono (fun _ => abs_nonneg _) (fun n => ?_)
    unfold F
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((a.power_rows n).absolute _ _) (abs_nonneg _)
  have u (n : ℕ) : IntervalIntegrable (fun t => F t n) volume 0 1 :=
    (show Continuous (fun t => F t n) by unfold F; fun_prop).intervalIntegrable _ _
  change (∫ t in (0:ℝ)..1, ∑' n, F t n) = _
  rw [← mean_tsum (F:=F) m u,series]
  exact tsum_congr fun n => by rw [mean]; unfold F; rw [intervalIntegral.integral_mul_const,coefficient_integral]

theorem correction_rows : Rows G α ((1-C)⁻¹*C) (correction A) := by
  rw [correction,a.integrated_neumann h]
  exact (a.series_rows (coefficient_mass a.pos h)).product a

theorem correction_series (x y : X) :
    correction A x y = ∑' n, coefficient n * power A (n+1) x y := by
  rw [correction,a.integrated_neumann h]
  exact a.series_comp (coefficient_mass a.pos h) x y

theorem correction_absolute (x y : X) :
    Mass (fun n => |coefficient n * power A (n+1) x y|) ((1-C)⁻¹*C) := by
  rw [mul_comm]
  refine ((coefficient_mass a.pos h).scale a.pos).mono (fun _ => abs_nonneg _) fun n => ?_
  rw [abs_mul,mul_left_comm C,← pow_succ']
  exact mul_le_mul_of_nonneg_left ((a.power_rows _).absolute _ _) (abs_nonneg _)

end Rows

end KSVacuum.Hessian.Cover
