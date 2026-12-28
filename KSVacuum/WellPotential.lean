import KSVacuum.TreeChart
import KSVacuum.Smoothing
import KSVacuum.FrequencyCeiling

/-!
# Inner and outer potential comparisons at s = x^(1/4)

The same exterior floor applies to the oscillator in the undilated
coordinates and to the physical potential at every configuration.
-/

noncomputable section
open Real
namespace KSVacuum.Well
open Hodge

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {s C : ℝ} {U A : Links}

def delta (C : ℝ) (N : ℕ) (s : ℝ) := C*(N:ℝ)^9*s

def barrier (N : ℕ) (s : ℝ) := 1/(32*π^2*(N:ℝ)^8*s^2)

def P (hm : 1 < m) (N : ℕ) (s : ℝ) (U : Links) :=
  (Plan.manuscript m hm N).2.potential Smoothing.profile 1 U / s^4

def G (hm : 1 < m) (N : ℕ) (s : ℝ) (A : Links) :=
  (1/2 * stiffness (Plan.manuscript m hm N).2 1 A) / s^4

theorem G_nonneg (hm : 1 < m) (N : ℕ) (s : ℝ) (A : Links) : 0 ≤ G hm N s A :=
  div_nonneg (mul_nonneg (by norm_num) (Oscillator.stiffness_nonneg _ zero_le_one _))
    (by positivity)

theorem outside_P (hm : 1 < m) (hm' : 36 ≤ m) (hs : 0 < s)
    (h : Coordinate hn U A) (hu : Unitary U) (hp : Periodic N U)
    (he : s^2 ≤ totalMass N A) : barrier N s ≤ P hm N s U := by
  have k := h.exterior m hm hm' Smoothing.profile hu hp he
  unfold barrier P
  apply le_trans _ (div_le_div_of_nonneg_right k (pow_nonneg hs.le 4))
  exact le_of_eq (by field_simp)

theorem outside_G (hm : 1 < m) (hn : 0 < N) (hs : 0 < s)
    (hp : Periodic N A) (ho : Orthogonal N A)
    (he : s^2 ≤ totalMass N A) : barrier N s ≤ G hm N s A := by
  have hc := coercive (Plan.manuscript m hm N).2 hn hp ho zero_le_one le_rfl
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₂ : 4 ≤ 32*π^2*(N:ℝ)^8 := by
    have ht := Real.sin_le (by positivity : 0 ≤ π/2)
    rw [Real.sin_pi_div_two] at ht
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 8) h₁) (sq_nonneg π)]
  calc
    _ ≤ 1/(4*s^2) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg s))
    _ = (s^2/4) / s^4 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [sq_nonneg s]) (by positivity)

theorem inside (hm : 1 < m) (hm' : 36 ≤ m) (hs : 0 < s) (hC : 30000 ≤ C)
    (h : Coordinate hn U A) (hu : Unitary U) (he : sqrt (totalMass N A) ≤ 2*s) :
    |P hm N s U - G hm N s A| ≤ delta C N s * G hm N s A := by
  have e := h.expansion m hm (by omega) Smoothing.profile hu
  have l := coercive (Plan.manuscript m hm N).2 hn h.1 h.2.2.1 zero_le_one le_rfl
  have hM := Linear.totalMass_nonneg N A
  have b := mul_le_mul_of_nonneg_left he (sq_nonneg (sqrt (totalMass N A)))
  rw [sq_sqrt hM] at b
  have t : sqrt (totalMass N A)^3 ≤ totalMass N A * (2*s) := by
    rw [pow_succ,sq_sqrt hM]; exact b
  unfold P G delta
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < s^4),← mul_div_assoc]
  apply div_le_div_of_nonneg_right (e.trans _) (by positivity)
  have k := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 6250*(N:ℝ)^9)
  have u := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 15000*(N:ℝ)^9*s)
  have a := Oscillator.stiffness_nonneg (Plan.manuscript m hm N).2 zero_le_one A
  have v := mul_le_mul_of_nonneg_right hC
    (by positivity : 0 ≤ (N:ℝ)^9*s*stiffness (Plan.manuscript m hm N).2 1 A)
  linarith only [k,u,v]

end KSVacuum.Well
