import KSVacuum.UniformCells
import KSVacuum.RationalLaw
import KSVacuum.CovarianceScale

/-!
# Polynomial grid and list precision at the scheduled coupling
-/

noncomputable section
open Finset Real
namespace KSVacuum.Initialization
open Cells

def grid (S : ℕ) := S^99
def denominator (S : ℕ) := 4*S^117

variable {S : ℕ}

theorem grid_pos (h : 2 ≤ S) : 0 < grid S := by
  have : 0 < S := by omega
  unfold grid
  positivity

theorem den_pos (h : 2 ≤ S) : 0 < denominator S := by
  have : 0 < S := by omega
  unfold denominator
  positivity

def roundedList (h : 2 ≤ S) := Law.approximate (den_pos h) (0 : Fin (grid S+1))

theorem list_precision (h : 2 ≤ S) (p : Law (Fin (grid S+1))) :
    (roundedList h p).error p ≤ 1 / (S:ℝ)^18 := by
  have hs : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hS := zero_lt_one.trans_le hs
  apply (Law.approximate_error (den_pos h) _ _).trans
  rw [Fintype.card_fin,grid,denominator]
  push_cast
  calc
    _ ≤ 2*((S^99 + (S:ℝ)^99)*(1/(4*S^117))) := by gcongr; exact one_le_pow₀ hs
    _ = _ := by field_simp; ring

def digitConstant (f : ℝ) := 6*(1+6*√(63/f)*√(1/f)) + 6*63*64

theorem inverse_estimates {f s : ℝ} (hf : 0 < f) (hs : 1 ≤ s) :
    √(63/s^124 / (f/s^129)) ≤ √(63/f)*s^3 ∧
    (√(f/s^129))⁻¹ ≤ √(1/f)*s^65 := by
  have hp := zero_lt_one.trans_le hs
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity),← pow_mul]
    calc
      _ = 63/f * s^5 := by field_simp
      _ ≤ _ := by gcongr; decide
  · apply le_of_sq_le_sq _ (by positivity)
    rw [inv_pow,sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity),← pow_mul,
      inv_div,div_eq_inv_mul,one_div]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) (by positivity)

set_option maxRecDepth 6000 in
theorem cost_estimate {f s : ℝ} {d : ℕ} (hf : 0 < f) (hs : 1 ≤ s)
    (hd : (d:ℝ) ≤ 6*s^2) :
    cost d (f/s^129) (63/s^124) (1/(8*s^100)) (1/s^18) ≤
      (1+6*√(63/f)*√(1/f))/s^18 := by
  have hp := zero_lt_one.trans_le hs
  obtain ⟨h1,h2⟩ := inverse_estimates hf hs
  have h3 : √d ≤ 3*s := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg s]⟩
  unfold cost
  rw [div_eq_mul_inv (_ * (_ * _)) (√_)]
  calc
    _ ≤ 1/s^18 + 2*(√(63/f)*s^3*(3*s*(1/s^100))*(√(1/f)*s^65)) := by
      gcongr
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = 1/s^18 + 6*√(63/f)*√(1/f)/s^31 := by field_simp; ring
    _ ≤ 1/s^18 + 6*√(63/f)*√(1/f)/s^18 := by gcongr; decide
    _ = _ := by rw [add_div]

set_option maxRecDepth 6000 in
theorem total_digit_cost {f s : ℝ} {d : ℕ} (hf : 0 < f) (hs : 1 ≤ s)
    (hd : (d:ℝ) ≤ 6*s^2) :
    d * cost d (f/s^129) (63/s^124) (1/(8*s^100)) (1/s^18) +
      d * (63/s^124) / (1/(8*s))^2 ≤ digitConstant f / s^16 := by
  have hp := zero_lt_one.trans_le hs
  calc
    _ ≤ 6*s^2*((1+6*√(63/f)*√(1/f))/s^18) + 6*s^2*(63/s^124)/(1/(8*s))^2 := by
      gcongr
      · unfold cost; positivity
      · exact cost_estimate hf hs hd
    _ = 6*(1+6*√(63/f)*√(1/f))/s^16 + 6*63*64/s^120 := by field_simp; ring
    _ ≤ 6*(1+6*√(63/f)*√(1/f))/s^16 + 6*63*64/s^16 := by gcongr; decide
    _ = _ := by rw [digitConstant,add_div]

end KSVacuum.Initialization
