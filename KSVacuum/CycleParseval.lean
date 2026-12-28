import Mathlib.Analysis.Fourier.ZMod
import KSVacuum.SlabBounds

/-!
# The one-dimensional spectral convention and its norm
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero N]

open ZMod

theorem inverse_sum (v : ZMod N → ℂ) (j : ZMod N) :
    ∑ i, stdAddChar (j*i) * dft v i = (N:ℂ) * v j := by
  have h := invDFT_apply (dft v) j
  simp only [LinearEquiv.symm_apply_apply,smul_eq_mul] at h
  rw [h,mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne N)]
  simp only [mul_comm j]

theorem pairing_parseval (u v : ZMod N → ℂ) :
    ∑ i, conj (dft u i) * dft v i = (N:ℂ)*∑ i, conj (u i)*v i := by
  simp only [dft_apply u,smul_eq_mul,map_sum,sum_mul,map_mul,AddChar.map_neg_eq_conj,
    starRingEnd_self_apply]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_comm _ (conj (u j)),mul_assoc,← mul_sum,inverse_sum]
  ring

theorem cycle_parseval (u : ZMod N → ℂ) : ∑ i, ‖dft u i‖^2 = (N:ℝ) * ∑ i, ‖u i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.sq_norm,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.normSq_eq_conj_mul_self,pairing_parseval]

theorem shift_dft (v : ZMod N → ℂ) (j : ZMod N) :
    dft (fun i => v (i+1)) j = stdAddChar j * dft v j := by
  rw [dft_apply,dft_apply,mul_sum]
  symm
  rw [← Equiv.sum_comp (Equiv.addRight 1) (fun i => stdAddChar j * (stdAddChar (-(i*j)) • v i))]
  apply sum_congr rfl
  intro i _
  simp only [Equiv.coe_addRight,smul_eq_mul,← mul_assoc,← AddChar.map_add_eq_mul]
  rw [show j + -((i+1)*j) = -(i*j) by ring]

def phase (k : ℕ) (j : ZMod N) := (k:ℂ) * (stdAddChar j - 1)

theorem diff_dft (v : ZMod N → ℂ) (j : ZMod N) :
    dft (fun i => k * (v (i+1) - v i)) j = phase k j * dft v j := by
  change dft ((k:ℂ) • ((fun i => v (i+1)) - v)) j = _
  rw [_root_.map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,shift_dft,phase]
  ring

end KSVacuum.Uneven.Slab
