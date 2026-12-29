import KSVacuum.MicroBarrierLinear

/-!
# Uniform per-link derivative controls of the transport fields
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type} {b : ℕ → Profile I} {s C : ℝ} {Y : LinkField I}

/-- Each coordinate derivative carries the intrinsic time power, including
the zeroth power for the leading transport. -/
structure Coefficients (b : ℕ → Profile I) (C s : ℝ) (Y : LinkField I) : Prop where
  first : ∀ j ≤ 3, ∀ e i, |grad e i (b j) s Y| ≤ C*s^j
  second : ∀ j ≤ 3, ∀ e i, |grad e i (grad e i (b j)) s Y| ≤ C*s^j

theorem sum_three {f : Fin 3 → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ 3 * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq ?_)
  simp

variable [Fintype I]

theorem sum_angles {f : I → Fin 3 → ℝ} {B : ℝ} (h : ∀ e i, |f e i| ≤ B) :
    |∑ e, ∑ i, f e i| ≤ (Fintype.card I:ℝ) * (3*B) := by
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun e _ => sum_three (h e))).trans_eq ?_)
  simp

variable (h : Coefficients b C s Y)
include h

theorem Coefficients.lap :
    |fieldLap (b 3 s) Y| ≤ (Fintype.card I:ℝ) * (3*(C*s^3)) := by
  simp only [fieldLap,lapAt_diff]
  exact sum_angles (h.second 3 le_rfl)

theorem Coefficients.pair (hc : 0 ≤ C) (hs : 0 ≤ s) (u : s ≤ 1)
    (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) (w : 3 ≤ i+j) :
    |pairing (b i s) (b j s) Y| ≤ (Fintype.card I:ℝ) * (3*(C^2*s^3)) := by
  unfold pairing pairAt
  apply sum_angles
  intro e k
  rw [abs_mul]
  refine (mul_le_mul (h.first i hi e k) (h.first j hj e k)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← sq,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs u w) (sq_nonneg _)

omit [Fintype I] in
theorem Coefficients.gradient (hc : 0 ≤ C) (hs : 0 ≤ s) (u : s ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (v : a ≤ 1) (e : I) (i : Fin 3) :
    |∑ j ∈ range 4, a^j * grad e i (b j) s Y| ≤ 4*C := by
  have d (j : ℕ) (hj : j ∈ range 4) : |a^j * grad e i (b j) s Y| ≤ C := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ha _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha v)).trans
      ((h.first j (by rw [mem_range] at hj; omega) e i).trans
        (mul_le_of_le_one_right hc (pow_le_one₀ hs u)))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum d).trans_eq ?_)
  simp

end Barrier

end KSVacuum.Physical.PW.Micro
