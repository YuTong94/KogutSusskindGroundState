import KSVacuum.PWMinorant

/-!
# The nonnegative remainder and its action on absolute values
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Transfer
variable {N m : ℕ} (p : Problem N m)
open InnerProductSpace

def remainder (w : RealSpace N) := (twenty p).op - (rho p*decay p 0) • rankOne ℝ w w

variable {w f g : RealSpace N}

theorem remainder_value (w f : RealSpace N) :
    remainder p w f = (twenty p).op f - (rho p*decay p 0 * ⟪w,f⟫_ℝ) • w := by
  rw [mul_smul]
  rfl

theorem from_tests (h : ∀ g : RealSpace N, 0 ≤ g → 0 ≤ ⟪f,g⟫_ℝ) : 0 ≤ f := by
  apply (Lp.coeFn_nonneg f).mp
  refine ae_le_of_forall_setIntegral_le (integrable_zero _ _ _)
    ((Lp.memLp f).integrable (by norm_num)) ?_
  intro A ha _
  simp only [Pi.zero_apply]
  rw [integral_zero,← Expansion.test_mark ha]
  exact h _ (Expansion.mark_pos ha)

theorem remainder_mono (hp : p.j = .full) (hw : 0 ≤ w) (hn : ‖w‖ = 1)
    (he : (twenty p).op w = decay p 0 • w) : Monotone (remainder p w) := by
  intro f g h
  rw [← sub_nonneg,← map_sub]
  apply from_tests
  intro y hy
  rw [remainder_value,inner_sub_left,real_inner_smul_left,sub_nonneg]
  exact minorant p hp hw hn he (sub_nonneg.mpr h) hy

theorem remainder_pair (hn : ‖w‖ = 1) (he : (twenty p).op w = decay p 0 • w)
    (f : RealSpace N) :
    ⟪w,remainder p w f⟫_ℝ = (1-rho p)*decay p 0*⟪w,f⟫_ℝ := by
  rw [remainder_value,inner_sub_right,← (twenty p).symmetric w f,he,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  ring

theorem remainder_excited (ho : ⟪w,p.basisReal 1⟫_ℝ = 0) :
    remainder p w (p.basisReal 1) = decay p 1 • p.basisReal 1 := by
  rw [remainder_value,ho,mul_zero,zero_smul,sub_zero,mode_eigen]

theorem absolute_scale {a : ℝ} (ha : 0 ≤ a) (v : RealSpace N) :
    |a • v| = a • |v| := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_abs (a • v),Lp.coeFn_smul a v,Lp.coeFn_smul a |v|,
    Lp.coeFn_abs v] with U e h k b
  rw [e,k,h,Pi.smul_apply,Pi.smul_apply,b,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_nonneg ha]

theorem decay_gap (hp : p.j = .full) : decay p 1 ≤ (1-rho p)*decay p 0 := by
  obtain ⟨w,hw,hw',hn,he,ho⟩ := positive_mode p
  let v := p.basisReal 1
  have r := remainder_mono p hp hw hn he
  have a : |remainder p w v| ≤ remainder p w |v| := by
    apply sup_le (r (le_abs_self v))
    rw [← map_neg]
    exact r (neg_le_abs v)
  rw [remainder_excited p ho,absolute_scale (decay_pos p 1).le] at a
  have b := inner_mono hw a
  rw [real_inner_smul_right,remainder_pair p hn he] at b
  have k : 0 < ⟪w,|v|⟫_ℝ := by
    rw [real_inner_comm]
    exact positive_pair (abs_nonneg _) (by
      intro h
      have d := congrArg norm h
      rw [norm_abs_eq_norm,norm_zero] at d
      exact p.basis_orth.ne_zero 1 (norm_eq_zero.mp d)) hw'
  exact le_of_mul_le_mul_right b k

end KSVacuum.Physical.PW
