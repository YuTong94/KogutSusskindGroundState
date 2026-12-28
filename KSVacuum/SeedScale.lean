import KSVacuum.WellWindow
import KSVacuum.LogThreshold

/-!
# A quantitative neighborhood for the single-well proof

One inverse power condition, with degree independent of the chosen m,
controls both localization and the energy error. The condition holds
uniformly below the logarithmic count threshold.
-/

noncomputable section
open Real
namespace KSVacuum.Well
open Oscillator

def radius (x : ℝ) := x ^ (1/4:ℝ)

def height (m N : ℕ) := (32+64*(m:ℝ))*(N:ℝ)^3

def Fits (C : ℝ) (m N : ℕ) (s : ℝ) := 100*C*(32+64*(m:ℝ))*(N:ℝ)^12*s ≤ 1

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {s C x : ℝ}

theorem radius_pos (hx : 0 < x) : 0 < radius x := Real.rpow_pos_of_pos hx _

theorem radius_pow (hx : 0 < x) : radius x ^ 4 = x := by
  unfold radius
  rw [← rpow_mul_natCast hx.le]
  norm_num

theorem height_ge (m : ℕ) (hn : 0 < N) :
    (12+24*(m:ℝ))*N^3 + 2*((3+6*(m:ℝ))*N) + 1 ≤ height m N := by
  have hl : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ := one_le_pow₀ (n := 3) hl
  have h₂ := pow_le_pow_right₀ hl (show 1 ≤ 3 by decide)
  rw [pow_one] at h₂
  unfold height
  nlinarith [mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ m by positivity)]

theorem window (hn : 0 < N) (hs : 0 < s) (hC : 30000 ≤ C) (h : Fits C m N s) :
    Window (delta C N s) (barrier N s) (height m N) := by
  have hC' : 0 < C := by linarith
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hh : 1 ≤ height m N := by
    unfold height
    nlinarith [one_le_pow₀ (n := 3) hN,show 0 ≤ (m:ℝ)*N^3 by positivity]
  have hd : 0 ≤ delta C N s := by unfold delta; positivity
  have he : error (delta C N s) (height m N) ≤ 1/10 := by
    unfold error delta height
    unfold Fits at h
    linarith only [h]
  refine ⟨hd,hh,he,?_⟩
  unfold error delta at he
  have ha : s ≤ 1 := by
    have hl : 1 ≤ 10*C*(N:ℝ)^9 * height m N :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hN)) hh
    linarith [mul_le_mul_of_nonneg_right hl hs.le]
  have hp : 64*π^2 ≤ C := by nlinarith [pi_pos,pi_le_four]
  have hu : 64*π^2*(N:ℝ)^8*s ≤ C*(N:ℝ)^9 :=
    (mul_le_of_le_one_right (by positivity) ha).trans
      (mul_le_mul hp (pow_le_pow_right₀ hN (by decide)) (by positivity) hC'.le)
  have hh' : 0 ≤ height m N := zero_le_one.trans hh
  unfold barrier
  rw [le_div_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right hu
    (show 0 ≤ s*height m N by positivity)]

theorem fits_small (C : ℝ) (hC : 30000 ≤ C) (m : ℕ) :
    Weak.small (fun x => ∀ {N : ℕ}, (N:ℝ) < (m:ℝ)^2 * Weak.R x^2 →
      Fits C m N (radius x)) := by
  apply (Weak.eventual_decay (by norm_num : (0:ℝ) < 1/4)
    (100*C*(32+64*(m:ℝ))*(m:ℝ)^24) 24 zero_lt_one).mono
  intro x hx _ h N hN
  have hC' : 0 < C := by linarith
  unfold Fits radius
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hN.le 12) (by positivity)) (by positivity)) ?_
  convert h using 1
  ring

end KSVacuum.Well
