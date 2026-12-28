import KSVacuum.SelectionClock

/-!
# The least dyadic clock with the prescribed linear window
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open Fourier

set_option maxRecDepth 8000

variable {S k : ℕ} {B x : ℝ}

def bits (B : ℝ) (S : ℕ) := Nat.clog 2 ⌈1024 * B * S⌉₊
def bins (B : ℝ) (S : ℕ) := 2 ^ bits B S

theorem bins_pos (B : ℝ) (S : ℕ) : 0 < bins B S := pow_pos (by decide) _

theorem enough (B : ℝ) (S : ℕ) : 1024 * B * S ≤ bins B S :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by decide) _))

theorem minimal (h : 1024 * B * S ≤ ((2^k:ℕ):ℝ)) : bits B S ≤ k :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr (Nat.ceil_le.mpr h)

theorem linear_window (hb : 1 ≤ B) (hs : 1 ≤ S) : (bins B S:ℝ) < 2048 * B * S := by
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast hs
  have g : 1 < 1024*B*S := by
    linarith only [mul_le_mul hb t zero_le_one (zero_le_one.trans hb)]
  have e : 1 < ⌈1024*B*S⌉₊ := Nat.lt_ceil.mpr (by simpa only [Nat.cast_one] using g)
  have k : 0 < bits B S := Nat.clog_pos (by decide) e
  have l : (↑(2^(bits B S).pred:ℕ):ℝ) < 1024*B*S :=
    Nat.lt_ceil.mp (Nat.pow_pred_clog_lt_self 2 e)
  rw [bins,← Nat.succ_pred_eq_of_pos k,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [l]

def clock (B : ℝ) (S : ℕ) := detector (bins_pos B S) B

theorem clock_accurate (hb : 1 ≤ B) (hs : 1 ≤ S) (hx : 0 ≤ x) (hx' : x ≤ B) :
    (clock B S).Accurate x (1/S) := by
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast hs
  apply linear_accuracy _ (zero_lt_one.trans_le hb)
    ((div_le_self zero_le_one t).trans hb) _ hx hx'
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (zero_lt_one.trans_le t)]
  exact enough _ _

end KSVacuum.Measurement.Selection
