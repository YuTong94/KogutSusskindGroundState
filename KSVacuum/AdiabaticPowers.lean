import KSVacuum.RelativeAdiabatic
import KSVacuum.RampBounds

/-!
# The S^530 ramp time after separating the relative derivative

The S^260 bound now applies to V. Only its square contributes at
order S^520. The remaining terms have lower powers.
-/

noncomputable section
namespace KSVacuum.Adiabatic

variable {L b M K S : ℝ}

theorem numerator_bound {s r k : ℝ} (hb : 0 ≤ b)
    (hm : 0 ≤ M) (hk : 0 ≤ K) (hs : 1 ≤ s)
    (hr' : r ≤ s) (hk' : k ≤ s^2) :
    4*(M*s)*L^2 + cost L (b*r) (M*s) (K*k) ≤
      (4*M*L^2 + cost L b M K)*s^2 := by
  have p := zero_le_one.trans hs
  have d : s ≤ s^2 := le_self_pow₀ hs (by decide)
  calc
    _ ≤ 4*(M*s^2)*L^2 + cost L (b*s) (M*s) (K*s^2) := by
      unfold cost
      gcongr
    _ = _ := by unfold cost; ring

theorem loss_power (hb : 0 ≤ b) (hm : 0 ≤ M) (hk : 0 ≤ K) (hs : 1 ≤ S) :
    loss (S^530) L (b*S^128) (M*S^260) (K*S^388) ≤
      (4*M*L^2 + cost L b M K)/S^10 := by
  have p := zero_lt_one.trans_le hs
  have h := numerator_bound (L := L) hb hm hk (one_le_pow₀ (n := 260) hs)
    (pow_le_pow_right₀ hs (by decide : 128 ≤ 260))
    (show S^388 ≤ (S^260)^2 by rw [← pow_mul]; exact pow_le_pow_right₀ hs (by decide))
  rw [loss]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ S^530)).trans_eq
  rw [← pow_mul,show 530 = 260*2+10 by decide,pow_add]
  field_simp

theorem scheduled_transport {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    {H A P R V U W : ℝ → B}
    (hb : 0 ≤ b) (hm : 0 ≤ M) (hk : 0 ≤ K) (hs : 1 ≤ S)
    (u : Evolution H U W (phase (S^530)))
    (h : Track H A P R V L (b*S^128) (M*S^260) (K*S^388)) :
    ‖W 1 * P 1 * U 1 - P 0‖ ≤ (4*M*L^2 + cost L b M K)/S^10 :=
  (transport (pow_pos (zero_lt_one.trans_le hs) _) u h).trans (loss_power hb hm hk hs)

end KSVacuum.Adiabatic
