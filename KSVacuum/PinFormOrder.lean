import KSVacuum.SemigroupOrder

/-!
# Inserting the pin changes the Hamiltonian by at most 16u/x
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

theorem real_integral_pair (v w : Hilbert N) :
    (⟪v,w⟫_ℂ).re = ∫ U, (⟪v U,w U⟫_ℂ).re ∂law N := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) v w)).symm

theorem pin_paired {hn : 0 < N} {j : Sector} (hm : 1 < m)
    {v w : States hn j} (hv : Nonnegative v) (hw : Nonnegative w) :
    (⟪v.val,pinOp hn hm w.val⟫_ℂ).re ∈ Set.Icc (0:ℝ) (16 * (⟪v.val,w.val⟫_ℂ).re) := by
  have h : ∀ᵐ U ∂law N, pinOp hn hm w.val U = (pin hn hm U : ℂ) * w.val U :=
    Multiplier.value (⟨pin hn hm,pin_measurable hn hm,fun z =>
      (abs_of_nonneg (pin_bounds hn hm z).1).le.trans
        (pin_bounds hn hm z).2⟩ : Multiplier (Config N) 16) w.val
  have e : ∀ᵐ U ∂law N, (⟪v.val U,pinOp hn hm w.val U⟫_ℂ).re ∈
      Set.Icc (0:ℝ) (16*(⟪v.val U,w.val U⟫_ℂ).re) := by
    filter_upwards [h,hv,hw] with U a b c
    rw [a,← smul_eq_mul (pin hn hm U:ℂ) (w.val U),inner_smul_right,Complex.re_ofReal_mul]
    have t : 0 ≤ (⟪v.val U,w.val U⟫_ℂ).re := by
      rw [b,c,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
      positivity
    exact ⟨mul_nonneg (pin_bounds hn hm U).1 t,mul_le_mul_of_nonneg_right (pin_bounds hn hm U).2 t⟩
  rw [real_integral_pair,real_integral_pair,← integral_const_mul]
  exact ⟨integral_nonneg_of_ae (e.mono fun _ k => k.1),integral_mono_ae
    (L2.integrable_inner (𝕜 := ℂ) v.val (pinOp hn hm w.val)).re
    ((L2.integrable_inner (𝕜 := ℂ) v.val w.val).re.const_mul _) (e.mono fun _ k => k.2)⟩

namespace Problem

abbrev bare : Problem N m := {p with u := 0, hu := le_rfl}

def shift := 16*p.u/p.x

theorem shift_nonneg : 0 ≤ p.shift :=
  div_nonneg (mul_nonneg (by norm_num) p.hu) p.hx.le

theorem split_pair (v w : p.State) :
    (pair p.hm p.x p.u v w).re = (pair p.hm p.x 0 v w).re +
      p.u/p.x * (⟪v.val,pinOp p.pos p.hm w.val⟫_ℂ).re := by
  rw [pair,pair,multiplier_apply,multiplier_apply,Complex.ofReal_zero,zero_smul,add_zero,
    inner_smul_right,inner_smul_right,inner_add_right,inner_smul_right,← Complex.ofReal_inv,
    Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem order_bare : p.bare.FormOrder p 0 0 := by
  intro z w hz hw
  refine ⟨z,w,rfl,rfl,?_⟩
  dsimp only [bare]
  rw [p.split_pair z w,← pair_flip p.hm p.x 0 z w,Complex.conj_re]
  simp only [zero_mul,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg p.hu p.hx.le) (pin_paired p.hm hz hw).1)

theorem order_shift : p.FormOrder p.bare 0 p.shift := by
  intro z w hz hw
  refine ⟨z,w,rfl,rfl,?_⟩
  dsimp only [bare]
  rw [p.split_pair w z,← pair_flip p.hm p.x 0 z w,Complex.conj_re,zero_mul,add_zero]
  have k := mul_le_mul_of_nonneg_left (pin_paired p.hm hw hz).2 (div_nonneg p.hu p.hx.le)
  apply add_le_add_right
  apply k.trans_eq
  rw [← inner_conj_symm z.val w.val,Complex.conj_re,shift]
  ring

end Problem
end KSVacuum.Physical
