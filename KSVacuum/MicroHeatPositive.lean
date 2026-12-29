import KSVacuum.MicroHeatSpatialLimit

/-!
# Positive lower bound and reversibility at the dyadic limit
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Function (uncurry)
variable {I : Type} [Fintype I] {V : LinkField I → ℝ}

theorem free_symm (s : ℝ) (P Q : LinkField I) : freeDensity s P Q = freeDensity s Q P :=
  prod_congr rfl fun _ _ => oneLink_symmetric _ _ _

theorem dyadic_symm (a s : ℝ) (V : LinkField I → ℝ) (n : ℕ) (P Q : LinkField I) :
    dyadicKernel a V n s P Q = dyadicKernel a V n s Q P := by
  induction n generalizing s P Q with
  | zero =>
    rw [dyadic_zero,magneticStep,magneticStep,free_symm _ P Q]
    ring
  | succ n ih =>
    rw [dyadic_succ,fieldChain,fieldChain]
    apply integral_congr_ae
    filter_upwards with Z
    rw [ih _ P Z,ih _ Z Q,mul_comm]

theorem limit_symm (a s : ℝ) (V : LinkField I → ℝ) (P Q : LinkField I) :
    kernelLimit a s V P Q = kernelLimit a s V Q P :=
  congrArg (fun f : ℕ → ℝ => limUnder atTop f) (funext fun n => dyadic_symm a s V n P Q)

variable {a s B : ℝ} (ha : 0 < a) (hs : 0 < s) (u : a*s ≤ 1)
  (v : Continuous V) (b : ∀ Z, V Z ≤ B)
include ha hs u v b

theorem dyadic_lower (n : ℕ) (P Q : LinkField I) :
    exp (-(s/a)*B) * freeDensity (a*s) P Q ≤ dyadicKernel a V n s P Q := by
  induction n generalizing s P Q with
  | zero =>
    rw [dyadic_zero,argument_form]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (free_pos (mul_pos ha hs) u P Q).le
    rw [stepArgument,show -(s/a)*B = -(s/(2*a))*(B+B) by ring]
    exact mul_le_mul_of_nonpos_left (add_le_add (b P) (b Q)) (by apply neg_nonpos.mpr; positivity)
  | succ n ih =>
    have t := half_pos hs
    have w := mul_pos ha t
    have y : a*(s/2) ≤ 1 := by linarith only [u]
    have c := free_continuous (I := I) w
    have d := dyadic_continuous ha t v n
    let C := exp (-(s/2/a)*B)
    have r := field_integrable c c P Q
    have z : 0 < C := exp_pos _
    have k := ih t y
    refine le_trans ?_ (integral_mono (r.const_mul (C*C)) (field_integrable d d P Q) ?_)
    · rw [integral_const_mul]
      change _ ≤ C*C * fieldChain (freeDensity _) (freeDensity _) P Q
      rw [freeChain w w,show a*(s/2)+a*(s/2) = a*s by ring]
      unfold C
      rw [← exp_add,show -(s/2/a)*B + -(s/2/a)*B = -(s/a)*B by ring]
    intro Z
    have h := mul_pos z (free_pos w y P Z)
    exact (le_of_eq (mul_mul_mul_comm _ _ _ _)).trans (mul_le_mul (k P Z) (k Z Q)
      (mul_nonneg z.le (free_pos w y Z Q).le) (h.le.trans (k P Z)))

end KSVacuum.Physical.PW.Micro
