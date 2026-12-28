import KSVacuum.Clipping

/-!
# Testing a nonnegative minimizer by its clipped deficit

On the support of the deficit d we have f = 1-d. The potential
contribution to the resulting energy bound therefore depends on d
alone and vanishes when d is an indicator.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar

variable {N m : ℕ} {hn : 0 < N} {j : Sector}

theorem magnetic_ae (hn : 0 < N) (v : Hilbert N) :
    ∀ᵐ U ∂law N, magneticOp hn v U = (mag hn U:ℂ) * v U :=
  Multiplier.value (⟨mag hn,mag_measurable hn,fun z =>
    (abs_of_nonneg (mag_bounds hn z).1).le.trans (mag_bounds hn z).2⟩ :
    Multiplier (Config N) (8*(N:ℝ)^4)) v

theorem pin_ae (hn : 0 < N) (hm : 1 < m) (v : Hilbert N) :
    ∀ᵐ U ∂law N, pinOp hn hm v U = (pin hn hm U:ℂ) * v U :=
  Multiplier.value (⟨pin hn hm,pin_measurable hn hm,fun z =>
    (abs_of_nonneg (pin_bounds hn hm z).1).le.trans (pin_bounds hn hm z).2⟩ :
    Multiplier (Config N) 16) v

theorem multiplier_ae (hn : 0 < N) (hm : 1 < m) (x u : ℝ) (v : Hilbert N) :
    ∀ᵐ U ∂law N, multiplier hn hm x u v U =
      (((mag hn U + u*pin hn hm U)/x:ℝ):ℂ) * v U := by
  rw [multiplier_apply]
  filter_upwards [Lp.coeFn_smul (x:ℂ)⁻¹ (magneticOp hn v + (u:ℂ) • pinOp hn hm v),
    Lp.coeFn_add (magneticOp hn v) ((u:ℂ) • pinOp hn hm v),Lp.coeFn_smul (u:ℂ) (pinOp hn hm v),
    magnetic_ae hn v,pin_ae hn hm v] with U a b c e f
  simp only [a,b,c,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,f]
  push_cast
  ring

theorem Nonnegative.clipped {v : States hn j} (h : Nonnegative v) :
    ∀ᵐ U ∂law N, (deficit v).val U = 0 ∨ v.val U = (one N - (deficit v).val) U := by
  filter_upwards [h,h.deficit_value,Lp.coeFn_sub (one N) (deficit v).val,
    wave_value (1 : Functions N)] with U a b c d
  change one N U = 1 at d
  rcases le_total 1 ‖v.val U‖ with e|e
  · left
    rw [b,max_eq_left (sub_nonpos.mpr e),Complex.ofReal_zero]
  · right
    rw [c,Pi.sub_apply,d,b,max_eq_right (sub_nonneg.mpr e),Complex.ofReal_sub,Complex.ofReal_one,
      sub_sub_cancel]
    exact a

namespace Problem
variable (p : Problem N m)

def centered : Hilbert N →L[ℂ] Hilbert N :=
  multiplier p.pos p.hm p.x p.u - (p.level 0:ℂ) • ContinuousLinearMap.id ℂ _

theorem centered_ae (v : Hilbert N) :
    ∀ᵐ U ∂law N, p.centered v U =
      ((((mag p.pos U + p.u*pin p.pos p.hm U)/p.x - p.level 0):ℝ):ℂ) * v U := by
  change ∀ᵐ U ∂law N, (multiplier p.pos p.hm p.x p.u v - (p.level 0:ℂ) • v) U = _
  filter_upwards [Lp.coeFn_sub (multiplier p.pos p.hm p.x p.u v) ((p.level 0:ℂ) • v),
    Lp.coeFn_smul (p.level 0:ℂ) v,multiplier_ae p.pos p.hm p.x p.u v] with U a b c
  rw [a,Pi.sub_apply,b,Pi.smul_apply,smul_eq_mul,c,Complex.ofReal_sub,sub_mul]

def interaction (w : Hilbert N) : ℝ := (⟪w,p.centered (one N - w)⟫_ℂ).re

theorem interaction_continuous : Continuous p.interaction := by
  unfold interaction
  exact Complex.continuous_re.comp
    (continuous_id.inner (p.centered.continuous.comp (continuous_const.sub continuous_id)))

theorem interaction_eq {w z : Hilbert N} (h : ∀ᵐ U ∂law N, w U = 0 ∨ z U = (one N-w) U) :
    p.interaction w = (⟪w,p.centered z⟫_ℂ).re := by
  unfold interaction
  apply congrArg Complex.re
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p.centered_ae z,p.centered_ae (one N-w),h] with U a b e
  rcases e with e|e
  · rw [e,inner_zero_left,inner_zero_left]
  · rw [a,b,e]

theorem indicator_interaction {w : Hilbert N} (h : ∀ᵐ U ∂law N, w U = 0 ∨ w U = 1) :
    p.interaction w = 0 := by
  rw [p.interaction_eq (z := 0),map_zero,inner_zero_right,Complex.zero_re]
  filter_upwards [h,Lp.coeFn_zero ℂ 2 (law N),Lp.coeFn_sub (one N) w,wave_value
    (1 : Functions N)] with U a b c d
  change one N U = 1 at d
  exact a.imp_right fun e => by rw [b,Pi.zero_apply,c,Pi.sub_apply,d,e,sub_self]

theorem clip_bound {v : p.State} (hv : v ∈ p.bottom) (h : Nonnegative v) :
    p.x/2 * casimir (deficit v) ≤ p.interaction (deficit v).val := by
  let w := deficit v
  have e : (p.x:ℂ)/2 * electric w v + ⟪w.val,p.centered v.val⟫_ℂ = 0 := by
    change _ + ⟪w.val,multiplier p.pos p.hm p.x p.u v.val - (p.level 0:ℂ) • v.val⟫_ℂ = _
    rw [inner_sub_right,inner_smul_right,← add_sub_assoc,← pair,sub_eq_zero]
    exact hv w
  have k := congrArg Complex.re e
  rw [show (p.x:ℂ)/2 = ((p.x/2:ℝ):ℂ) by push_cast; rfl,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.zero_re] at k
  rw [p.interaction_eq h.clipped]
  exact (mul_le_mul_of_nonneg_left (deficit_dissipation v) (half_pos p.hx).le).trans
    (by change p.x/2 * -(electric w v).re ≤ (⟪w.val,p.centered v.val⟫_ℂ).re; linarith only [k])

end Problem
end KSVacuum.Physical
