import KSVacuum.MicroHeatPropagate
import KSVacuum.MicroHeatMarkedBound

/-!
# Summable dyadic increments at every fixed positive heat time
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {I : Type} [Fintype I] {V : LinkField I → ℝ} {a s K : ℝ}
  (ha : 0 < a) (hs : 0 < s) (small : 36*(a*s) ≤ 1)
  (v : Continuous V) (p : ∀ Z, 0 ≤ V Z) (hK : 0 ≤ K)
  (lip : ∀ P Q, |V P - V Q| ≤ K * displacement P Q)
include ha hs small v p hK lip

theorem dyadic_error (n : ℕ) (P Q : LinkField I) :
    |dyadicKernel a V (n+1) s P Q - dyadicKernel a V n s P Q| ≤
      unitError I a K s * (√(1/2))^n * freeDensity (errorTime n (a*s)) P Q := by
  induction n generalizing s P Q with
  | zero =>
    rw [errorTime_zero,pow_zero,mul_one]
    exact first_defect ha hs hK small v p lip P Q
  | succ n ih =>
    have t := half_pos hs
    have w : 36*(a*(s/2)) ≤ 1 := by linarith only [small]
    have y : a*(s/2) ≤ 1 := by linarith only [w]
    have d := mul_pos ha t
    have r := d.trans_le (errorTime_bounds d n).1
    have b := propagate_error r d
      (dyadic_continuous ha t v (n+1)) (dyadic_continuous ha t v n)
      (dyadic_range ha t v p y (n+1)) (dyadic_range ha t v p y n) (ih t w) P Q
    rw [← mul_assoc 2,unitError_half] at b
    rw [dyadic_succ a V (n+1) s,dyadic_succ a V n s,errorTime_step,pow_succ]
    exact b.trans_eq (by ring)

theorem dyadic_bound (n : ℕ) (P Q : LinkField I) :
    |dyadicKernel a V (n+1) s P Q - dyadicKernel a V n s P Q| ≤
      unitError I a K s * (upperRatio * heatScale (a*s)) ^ Fintype.card I * (√(1/2))^n := by
  apply (dyadic_error ha hs small v p hK lip n P Q).trans
  have d := mul_pos ha hs
  obtain ⟨l,u⟩ := errorTime_bounds d n
  have t := d.trans_le l
  have e := free_upper t (u.trans small) P Q
  have b := e.trans (pow_le_pow_left₀ (mul_nonneg upperRatio_pos.le (heatScale_pos t).le)
    (mul_le_mul_of_nonneg_left (heatScale_anti d l) upperRatio_pos.le) _)
  rw [mul_right_comm (unitError I a K s) ((upperRatio * heatScale (a*s)) ^ Fintype.card I)]
  exact mul_le_mul_of_nonneg_left b (mul_nonneg (unitError_nonneg ha hs hK) (by positivity))

end KSVacuum.Physical.PW.Micro
