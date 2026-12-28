import KSVacuum.Unconditional

/-!
# Polynomial clock, register and test counts in the revised algorithm
-/

noncomputable section
namespace KSVacuum.Physical.Poly
open Measurement Measurement.Selection Simulation
attribute [local instance] Physical.complete
set_option maxRecDepth 8000

variable {N m n S p : ℕ} {hn : 0 < N} {hm : 1 < m} {x g ε : ℝ}

variable {e : Enclosure x}

theorem Enclosure.bound_eq (e : Enclosure x) (N S : ℕ) :
    (e.bound N (Ramp.twiceSpin S) : ℝ) =
      1 + (e.hi:ℝ) * N^2 * (S:ℝ)^236 * ((S:ℝ)^236+1) + 8*(N:ℝ)^4/e.lo := by
  unfold Enclosure.bound Ramp.twiceSpin
  push_cast
  ring

def Enclosure.factor (e : Enclosure x) : ℝ := 1 + 2*e.hi + 8/(e.lo:ℝ)

theorem Enclosure.polynomial (e : Enclosure x) (hN : N ≤ S) (hs : 1 ≤ S) :
    (e.bound N (Ramp.twiceSpin S) : ℝ) ≤ e.factor * (S:ℝ)^474 := by
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast hs
  have hx := e.pos.trans (e.lower.trans e.upper)
  have l := e.pos
  have v : (N:ℝ) ≤ S := by exact_mod_cast hN
  have a : (N:ℝ)^4 ≤ (S:ℝ)^474 :=
    (pow_le_pow_left₀ (by positivity) v _).trans (pow_le_pow_right₀ t (by decide))
  have b : (S:ℝ)^236+1 ≤ (S:ℝ)^236 + S^236 := add_le_add le_rfl (one_le_pow₀ t)
  rw [e.bound_eq]
  calc
    _ ≤ (S:ℝ)^474 + e.hi * (S:ℝ)^2 * (S:ℝ)^236 * ((S:ℝ)^236+S^236) +
        8*(S:ℝ)^474/e.lo := by
      exact add_le_add (add_le_add (one_le_pow₀ t)
        (mul_le_mul (by gcongr) b (by positivity) (by positivity)))
        (div_le_div_of_nonneg_right (by gcongr) l.le)
    _ = _ := by unfold Enclosure.factor; ring

theorem Enclosure.clock_size (e : Enclosure x) (hN : N ≤ S) (hs : 1 ≤ S) :
    (bins (e.bound N (Ramp.twiceSpin S)) S:ℝ) < 2048 * e.factor * (S:ℝ)^475 := by
  have hb := (bandwidth_one N (Ramp.twiceSpin S) (e.pos.trans e.lower)).trans
    (e.upper_bound _ _)
  apply (linear_window hb hs).trans_le
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (e.polynomial hN hs) (by norm_num : (0:ℝ) ≤ 2048))
    (Nat.cast_nonneg (α := ℝ) S)).trans_eq
  ring

theorem registers (hs : 1 ≤ S) (hp : p ≤ S) : total (Choice S) p ≤ 24*S^2 := by
  rw [total_eq,Fintype.card_fin,copies]
  have a := Nat.log_le_self 2 S
  have b : 4*p+20 ≤ 24*S := by omega
  exact (Nat.mul_le_mul a b).trans_eq (by ring)

theorem repetitions (hs : 1 ≤ S) (hp : p ≤ S) :
    count (total (Choice S) p) p ≤ 2*p+2*Nat.clog 2 S+18 := by
  have h : total (Choice S) p ≤ 2^(5+Nat.clog 2 S*2) := by
    rw [pow_add,pow_mul]
    exact (registers hs hp).trans (Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) S) _))
  have l := (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr h
  apply (counts _ _).2.1.trans
  unfold thresholdBits
  omega

end KSVacuum.Physical.Poly
