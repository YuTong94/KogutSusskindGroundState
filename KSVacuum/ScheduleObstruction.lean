import KSVacuum.RampSpeed

/-!
# A failure of the stated B₁ estimate in §7.4

Even fixing N and increasing the precision, no constant multiple of
S^260 can bound the first operator derivative along the ramp. The
schedule variable S can realize every large integer at this fixed N.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical.Ramp

theorem larger_power {a b C : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {i j : ℕ} (h : i < j) :
    ∀ᶠ S : ℕ in atTop, C*(S:ℝ)^i < a*(S:ℝ)^j - b := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((C+b)/a)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with S hs hs'
  have he : C+b < a*(S:ℝ) := by rwa [div_lt_iff₀' ha] at hs
  have k := mul_lt_mul_of_pos_right he (pow_pos (zero_lt_one.trans_le hs') i)
  have l : a*(S:ℝ)*(S:ℝ)^i ≤ a*(S:ℝ)^j := by
    rw [mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs' h) ha.le
  rw [add_mul] at k
  exact lt_sub_iff_add_lt.mpr ((add_le_add_right
    (le_mul_of_one_le_right hb (one_le_pow₀ hs')) _).trans_lt (k.trans_le l))

theorem schedule_realized {N S : ℕ} (h : N+1 ≤ S) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ⌈((N:ℝ)+1)/ε⌉₊ = S := by
  have s : 0 < (S:ℝ) := by exact_mod_cast (by omega : 0 < S)
  refine ⟨((N:ℝ)+1)/S,by positivity,(div_le_one s).mpr (by exact_mod_cast h),?_⟩
  rw [div_div_cancel₀ (by positivity : (N:ℝ)+1 ≠ 0),Nat.ceil_natCast]

set_option maxRecDepth 4000
variable {N m : ℕ} (hn : 0 < N) (hN : 2 ≤ N) (hm : 1 < m) {X : ℝ}
include hN

theorem exceeds_claim (hX : 0 < X) (C : ℝ) :
    ∀ᶠ S : ℕ in atTop, C*(S:ℝ)^260 < ‖deriv (scheduled hn hm X S) (1/2)‖ := by
  have h := larger_power (C := C) (by positivity : 0 < X/4)
    (by positivity : 0 ≤ 4/X * (8*(N:ℝ)^4+16)) (by decide : 260 < 472)
  filter_upwards [h,eventually_ge_atTop N] with S hs hk
  exact hs.trans_le (scheduled_lower hn hN hm hX hk)

theorem no_speed_bound (hX : 0 < X) :
    ¬ ∃ C : ℝ, ∀ᶠ S : ℕ in atTop, ‖deriv (scheduled hn hm X S) (1/2)‖ ≤ C*(S:ℝ)^260 := by
  rintro ⟨C,h⟩
  obtain ⟨_,a,b⟩ := ((exceeds_claim hn hN hm hX C).and h).exists
  exact a.not_ge b

end KSVacuum.Physical.Ramp
